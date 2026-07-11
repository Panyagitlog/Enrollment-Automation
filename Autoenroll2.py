import os
import re
import shutil
import threading
import hashlib
import datetime
import itertools
import queue
import platform
import logging
import math
from pathlib import Path
from datetime import datetime as dt
from typing import Any
from tkinter import filedialog, messagebox
from tkinter import ttk
import tkinter as tk

try:
    from tkinterdnd2 import DND_FILES, TkinterDnD
    dnd_available = True
except ImportError:
    dnd_available = False

import pandas as pd
import pdfplumber
import pytesseract
from pdf2image import convert_from_path
from PIL import Image, ImageTk, ImageDraw, ImageFilter

try:
    import customtkinter as ctk
    ctk_available = True
except ImportError:
    ctk_available = False

try:
    from rapidfuzz import fuzz
    def fuzzy_ratio(a: str, b: str) -> int:
        return int(fuzz.partial_ratio(a, b))
except ImportError:
    from difflib import SequenceMatcher
    def fuzzy_ratio(a: str, b: str) -> int:
        return int(SequenceMatcher(None, a, b).ratio() * 100)

# ─────────────────────────────────────────
# App Metadata
# ─────────────────────────────────────────
APP_VERSION = "2.0.1"
APP_NAME    = "DocVerify Pro"
APP_TAGLINE = "AI-Powered Enrollment Verification"

# ─────────────────────────────────────────
# Configuration
# ─────────────────────────────────────────
TESSERACT_CMD = r"C:\Program Files\Tesseract-OCR\tesseract.exe"
POPPLER_PATH  = r"C:\poppler\Library\bin"
pytesseract.pytesseract.tesseract_cmd = TESSERACT_CMD

SUPPORTED_PDF_EXTENSIONS    = [".pdf"]
DEFAULT_NAME_MATCH_THRESHOLD = 76

# ─────────────────────────────────────────
# Design Tokens
# ─────────────────────────────────────────
C = {
    "bg":            "#0a0f1e",
    "surface":       "#0d1426",
    "panel":         "#111827",
    "card":          "#1a2235",
    "card_hover":    "#1e2a42",
    "border":        "#1e3a5f",
    "border_subtle": "#162032",
    "accent":        "#3b82f6",
    "accent_dim":    "#1d4ed8",
    "accent_glow":   "#60a5fa",
    "cyan":          "#06b6d4",
    "cyan_dim":      "#0891b2",
    "success":       "#22c55e",
    "success_dim":   "#16a34a",
    "error":         "#ef4444",
    "error_dim":     "#dc2626",
    "warn":          "#f59e0b",
    "warn_dim":      "#d97706",
    "text":          "#f1f5f9",
    "text_sec":      "#64748b",
    "text_muted":    "#334155",
    "sidebar":       "#080d1a",
    "sidebar_hover": "#0f1a2e",
    "sidebar_active":"#141f35",
}

FONT_MONO  = ("Consolas", 9)
FONT_BODY  = ("Segoe UI", 10)
FONT_BOLD  = ("Segoe UI Semibold", 10)
FONT_LARGE = ("Segoe UI", 12)
FONT_TITLE = ("Segoe UI Light", 18)
FONT_HERO  = ("Segoe UI Light", 24)

RADIUS = 12
PAD    = 16

# ─────────────────────────────────────────
# Utility Helpers
# ─────────────────────────────────────────
def ensure_folder(path: str) -> None:
    os.makedirs(path, exist_ok=True)

def file_hash(path: str, chunk_size: int = 8192) -> str:
    sha = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(chunk_size), b""):
            sha.update(chunk)
    return sha.hexdigest()

def normalize_text(value) -> str:
    if value is None:
        return ""
    # Collapse all whitespace (including newlines from OCR) into single spaces
    return re.sub(r"\s+", " ", str(value).strip()).lower()

def normalize_name_tokens(value) -> list:
    text = normalize_text(value)
    tokens = re.split(r"[\s,;\-_/]+", text)
    return [t for t in tokens if t]

def compare_name_variants(expected: str, actual: str):
    expected_norm = normalize_text(expected)
    actual_norm   = normalize_text(actual)
    if not expected_norm or not actual_norm:
        return None

    expected_tokens = normalize_name_tokens(expected_norm)
    actual_tokens   = normalize_name_tokens(actual_norm)
    if not expected_tokens or not actual_tokens:
        return None

    best_score = fuzzy_ratio(expected_norm, actual_norm)
    if 1 <= len(actual_tokens) <= 4:
        for perm in itertools.permutations(actual_tokens):
            candidate  = " ".join(perm)
            best_score = max(best_score, fuzzy_ratio(expected_norm, candidate))
    return best_score

def normalize_aadhaar(value) -> str:
    if value is None:
        return ""
    return re.sub(r"[^0-9]", "", str(value))

def normalize_code(value) -> str:
    if value is None:
        return ""
    return re.sub(r"\s+", "", str(value).strip()).upper()

def parse_date(value):
    if value is None:
        return None
    if isinstance(value, datetime.date):
        return value
    text = str(value).strip().replace(".", "/").replace("-", "/")
    for pattern in ["%d/%m/%Y", "%d/%m/%y", "%Y/%m/%d", "%Y-%m-%d"]:
        try:
            return dt.strptime(text, pattern).date()
        except Exception:
            continue
    try:
        return dt.fromisoformat(text).date()
    except Exception:
        return None

def format_date(value) -> str:
    if isinstance(value, datetime.date):
        return value.strftime("%Y-%m-%d")
    try:
        return dt.fromisoformat(str(value)).strftime("%Y-%m-%d")
    except Exception:
        return str(value)

# ─────────────────────────────────────────
# Course Name Fuzzy Matching
# FIX: standalone helper so verify() can call it cleanly
# Handles "Advanced Skill Diploma", OCR spacing/newline variants
# ─────────────────────────────────────────
# Keyword groups that should be treated as equivalent when fuzzy-matching
_COURSE_EQUIV_PATTERNS = [
    re.compile(r"advanced\s+skill\s+diploma", re.IGNORECASE),
    re.compile(r"skill\s+diploma",             re.IGNORECASE),
    re.compile(r"work\s+integrated",            re.IGNORECASE),
]

def normalize_course_name(value: str) -> str:
    """
    Normalise a course name for comparison:
    - lower-case, collapse whitespace
    - collapse OCR artefacts like extra newlines already handled by normalize_text
    """
    text = normalize_text(value)
    # Collapse any remaining multi-space left after normalize_text
    text = re.sub(r"\s{2,}", " ", text)
    return text

def course_names_match(expected: str, extracted: str, threshold: int = 70) -> bool:
    """
    Return True when the two course names are close enough.

    Strategy: token-set overlap, which correctly handles the case where the
    Excel DB holds a short keyword like 'Advanced Skill Diploma' and the PDF
    contains the full programme title
    'Work Integrated Advanced Skill Diploma in Automotive Manufacturing'.

    token_set_ratio (rapidfuzz) or a word-overlap fallback is used instead of
    plain fuzzy_ratio / partial_ratio, which scores the short-vs-long case too
    low (~50) because it measures character overlap of the full strings.
    """
    exp = normalize_course_name(expected)
    ext = normalize_course_name(extracted)
    if not exp or not ext:
        return False

    try:
        # rapidfuzz token_set_ratio: ignores word order and handles subsets well
        from rapidfuzz import fuzz as _fuzz
        score = int(_fuzz.token_set_ratio(exp, ext))
    except ImportError:
        # Fallback: what fraction of the *shorter* name's words appear in the longer?
        tokens_exp = set(exp.split())
        tokens_ext = set(ext.split())
        shorter     = tokens_exp if len(tokens_exp) <= len(tokens_ext) else tokens_ext
        longer      = tokens_ext if len(tokens_exp) <= len(tokens_ext) else tokens_exp
        overlap     = len(shorter & longer)
        score       = int(overlap / max(len(shorter), 1) * 100)

    return score >= threshold

# ─────────────────────────────────────────
# Excel Database
# ─────────────────────────────────────────
class ExcelDatabase:
    REQUIRED_COLUMNS = ["Code", "Student Name", "Aadhaar Number",
                        "Course Start Date", "Course End Date"]
    OPTIONAL_COLUMNS = ["Course Name", "Course Title", "Program Name"]

    def __init__(self, path: str):
        self.path = path
        self.df   = pd.DataFrame()
        self.course_column = "Course Name"
        self.load_excel()

    def load_excel(self):
        self.df = pd.read_excel(self.path, dtype=str)
        self.df.columns = [str(col).strip() for col in self.df.columns]

        missing = [c for c in self.REQUIRED_COLUMNS if c not in self.df.columns]
        if missing:
            raise ValueError(f"Excel missing required columns: {', '.join(missing)}")

        for col in self.REQUIRED_COLUMNS:
            if col not in self.df.columns:
                self.df[col] = ""
        for col in self.OPTIONAL_COLUMNS:
            if col not in self.df.columns:
                self.df[col] = ""

        self.course_column = next(
            (c for c in self.OPTIONAL_COLUMNS
             if c in self.df.columns and self.df[c].astype(str).str.strip().any()),
            self.OPTIONAL_COLUMNS[0]
        )

        for col in ["Extracted_Name", "Extracted_Aadhaar", "Extracted_Start_Date",
                    "Extracted_End_Date", "Extracted_Course_Name", "Match Status",
                    "Failure Reason", "Processed Time", "Scan Remark", "Remark", "Source PDF"]:
            if col not in self.df.columns:
                self.df[col] = ""

    def get_lookup(self):
        return {normalize_code(row["Code"]): idx for idx, row in self.df.iterrows()}

    def append_failed_record(self, extracted, status, reason, source_file=""):
        row = {
            "Code":                  extracted.get("code", ""),
            "Student Name":          extracted.get("name", ""),
            "Aadhaar Number":        extracted.get("aadhaar", ""),
            "Course Start Date":     extracted.get("start_date", ""),
            "Course End Date":       extracted.get("end_date", ""),
            "Course Name":           extracted.get("course_name", ""),
            "Extracted_Name":        extracted.get("name", ""),
            "Extracted_Aadhaar":     extracted.get("aadhaar", ""),
            "Extracted_Start_Date":  extracted.get("start_date", ""),
            "Extracted_End_Date":    extracted.get("end_date", ""),
            "Extracted_Course_Name": extracted.get("course_name", ""),
            "Match Status":          status,
            "Failure Reason":        reason,
            "Scan Remark":           extracted.get("scan_issue", ""),
            "Remark":                reason,
            "Source PDF":            source_file,
            "Processed Time":        dt.now().strftime("%Y-%m-%d %H:%M:%S"),
        }
        for col in self.df.columns:
            if col not in row:
                row[col] = ""
        self.df = pd.concat([self.df, pd.DataFrame([row])], ignore_index=True)

    def update_row(self, idx, extracted, status, reason):
        self.df.at[idx, "Extracted_Name"]        = extracted.get("name", "")
        self.df.at[idx, "Extracted_Aadhaar"]     = extracted.get("aadhaar", "")
        self.df.at[idx, "Extracted_Start_Date"]  = extracted.get("start_date", "")
        self.df.at[idx, "Extracted_End_Date"]    = extracted.get("end_date", "")
        self.df.at[idx, "Extracted_Course_Name"] = extracted.get("course_name", "")
        self.df.at[idx, "Match Status"]          = status
        self.df.at[idx, "Failure Reason"]        = reason
        self.df.at[idx, "Scan Remark"]           = extracted.get("scan_issue", "")
        self.df.at[idx, "Remark"]                = reason
        self.df.at[idx, "Processed Time"]        = dt.now().strftime("%Y-%m-%d %H:%M:%S")

    def save_report(self, output_folder):
        ensure_folder(output_folder)
        ts   = dt.now().strftime("%Y%m%d_%H%M%S")
        path = os.path.join(output_folder, f"VERIFICATION_REPORT_{ts}.xlsx")
        self.df.to_excel(path, index=False)
        return path

    def export_failed(self, output_folder):
        ensure_folder(output_folder)
        rows = self.df[self.df["Match Status"].str.contains("Failed", na=False)]
        if rows.empty:
            return None
        ts   = dt.now().strftime("%Y%m%d_%H%M%S")
        path = os.path.join(output_folder, f"FAILED_REPORT_{ts}.xlsx")
        rows.to_excel(path, index=False)
        return path

# ─────────────────────────────────────────
# PDF Extractor
# FIX: extract_fields() completely restructured
#   - course name split pattern no longer uses bare "Course"/"Program"
#     (those words appear in field LABELS and would prematurely cut multiline names)
#   - m4 variable is always assigned before use
#   - all returns are inside the function
# ─────────────────────────────────────────
class PDFExtractor:
    def __init__(self, poppler_path=None):
        self.poppler_path = poppler_path or POPPLER_PATH

    # ------------------------------------------------------------------
    def extract_text(self, pdf_path):
        """Try pdfplumber first; fall back to Tesseract OCR if needed."""
        raw        = ""
        scan_issue = ""

        try:
            with pdfplumber.open(pdf_path) as doc:
                for page in doc.pages:
                    raw += (page.extract_text() or "") + "\n"
        except Exception as exc:
            scan_issue = f"Text extraction failed: {exc}"
            raw        = ""

        if len(raw.strip()) < 20:
            ocr_text = self.ocr_pdf(pdf_path)
            if ocr_text.strip():
                scan_issue = scan_issue or "OCR fallback used"
            else:
                scan_issue = scan_issue or "Unable to extract usable text from PDF"
            raw = ocr_text

        return raw, scan_issue

    # ------------------------------------------------------------------
    def ocr_pdf(self, pdf_path):
        """Convert PDF pages to images and run Tesseract OCR on each."""
        out = ""
        try:
            if self.poppler_path and os.path.isdir(self.poppler_path):
                images = convert_from_path(pdf_path, dpi=250,
                                           poppler_path=self.poppler_path)
            else:
                images = convert_from_path(pdf_path, dpi=250)
        except Exception:
            return out

        for img in images:
            out += pytesseract.image_to_string(
                img, lang="eng", config="--oem 3 --psm 6"
            ) + "\n"
        return out

    # ------------------------------------------------------------------
    def extract_fields(self, text):
        """
        Extract structured fields from raw PDF text.

        Fixed issues compared to original:
        1. Course-name split pattern no longer includes bare 'Course'/'Program'
           so multiline names like
           'Work Integrated Advanced Skill Diploma in Automotive Manufacturing'
           are captured in full.
        2. m4 is always defined before use (was unbound when no regex matched).
        3. All code paths end inside this method – no stray returns outside.
        """
        data = {
            "code":        "",
            "name":        "",
            "aadhaar":     "",
            "start_date":  "",
            "end_date":    "",
            "course_name": "",
        }
        text = text.replace("\r", "\n")

        # ── Enrollment code ──────────────────────────────────────
        m = re.search(r"\bDMCFSJU\d+\b", text, re.IGNORECASE)
        if m:
            data["code"] = m.group(0).strip()

        # ── Aadhaar number ───────────────────────────────────────
        m = re.search(r"\b[2-9]\d{3}\s?\d{4}\s?\d{4}\b", text)
        if m:
            data["aadhaar"] = normalize_aadhaar(m.group(0))

        # ── Date extractor helper (inline, uses outer `text`) ────
        def extract_labeled_date(labels):
            for lp in labels:
                m2 = re.search(lp, text, re.IGNORECASE)
                if m2:
                    cand = m2.group(1).strip()
                    # Stop at next field label or line break
                    cand = re.split(r"[\n\r]|Course|Aadhaar|DOB|Start|End",
                                    cand)[0].strip()
                    p = parse_date(cand)
                    if p:
                        return p
            return None

        # ── Start / End dates ────────────────────────────────────
        sd = extract_labeled_date([
            r"Course Start Date[:\-\s]*([0-9]{1,2}[\/\-.][0-9]{1,2}[\/\-.][0-9]{2,4})",
            r"Start Date[:\-\s]*([0-9]{1,2}[\/\-.][0-9]{1,2}[\/\-.][0-9]{2,4})",
        ])
        ed = extract_labeled_date([
            r"Course End Date[:\-\s]*([0-9]{1,2}[\/\-.][0-9]{1,2}[\/\-.][0-9]{2,4})",
            r"End Date[:\-\s]*([0-9]{1,2}[\/\-.][0-9]{1,2}[\/\-.][0-9]{2,4})",
        ])

        if sd:
            data["start_date"] = sd.strftime("%Y-%m-%d")
        if ed:
            data["end_date"]   = ed.strftime("%Y-%m-%d")

        # Fallback: grab first two bare dates in the document
        if not (sd and ed):
            dates = [parse_date(x)
                     for x in re.findall(r"\b\d{1,2}[/-]\d{1,2}[/-]\d{2,4}\b", text)]
            dates = [d for d in dates if d]
            if len(dates) >= 2:
                if not data["start_date"]:
                    data["start_date"] = dates[0].strftime("%Y-%m-%d")
                if not data["end_date"]:
                    data["end_date"]   = dates[1].strftime("%Y-%m-%d")

        # ── Student name ─────────────────────────────────────────
        name_patterns = [
            r"Student\s+Trainee\s+Full\s+Name\s*[:\-]?\s*(.+)",
            r"Student\s+Name\s*[:\-]?\s*(.+)",
            r"Trainee\s+Name\s*[:\-]?\s*(.+)",
            r"Participant\s+Name\s*[:\-]?\s*(.+)",
            r"Name\s*[:\-]\s*(.+)",
        ]
        for pat in name_patterns:
            m3 = re.search(pat, text, re.IGNORECASE)
            if m3:
                # Stop at the first field-label boundary or line break
                cand = re.split(r"[\n\r]|Course|Aadhaar|DOB",
                                m3.group(1).strip())[0].strip().lstrip(":").strip()
                if len(cand) > 2:
                    data["name"] = cand
                    break

        # If still empty, take the first plausible short line
        if not data["name"]:
            for line in [ln.strip() for ln in text.splitlines() if ln.strip()]:
                if ("name" not in line.lower()
                        and len(line.split()) >= 2
                        and len(line) <= 45
                        and any(c.isalpha() for c in line)):
                    data["name"] = line
                    break

        # ── Course name ──────────────────────────────────────────
        # IMPORTANT FIX: the split guard must NOT include bare "Course" or
        # "Program" because those words appear inside long course titles like
        # "Work Integrated Advanced Skill Diploma in Automotive Manufacturing".
        # We only split on explicit LABEL patterns followed by a colon/newline,
        # or on hard field boundaries (Aadhaar, DOB, Start Date, End Date).
        course_stop = re.compile(
            r"[\n\r](?=\s*(?:Aadhaar|DOB|Course\s+Start|Course\s+End|"
            r"Start\s+Date|End\s+Date|Student|Trainee|Participant|"
            r"Enrollment|Enrolment|Code\b))",
            re.IGNORECASE,
        )

        course_patterns = [
            r"(?:Course|Program|Training)\s+(?:Name|Title)\s*[:\-]\s*(.+)",
            r"(?:Course|Program|Training)\s*[:\-]\s*(.+)",
        ]

        # FIX: initialise m4 to None so it is always bound
        m4 = None
        for pat in course_patterns:
            m4 = re.search(pat, text, re.IGNORECASE)
            if m4:
                break   # stop at first match; m4 is now valid

        if m4:
            raw_course = m4.group(1).strip()
            # Replace newlines with a space first (OCR line-wrapping)
            raw_course = re.sub(r"[\r\n]+", " ", raw_course)
            # Now stop at hard field boundaries
            raw_course = course_stop.split(raw_course)[0].strip()
            # Strip any residual label prefix like "Name:" or "Title:"
            raw_course = re.sub(r"^(Name|Title)\s*[:\-]\s*", "",
                                 raw_course, flags=re.IGNORECASE).strip()
            # Collapse internal whitespace from OCR artefacts
            raw_course = re.sub(r"\s{2,}", " ", raw_course)
            if len(raw_course) > 2:
                data["course_name"] = raw_course

        return data   # ← always inside extract_fields()


# ─────────────────────────────────────────
# Verifier
# FIX: duplicate end-date mismatch block removed
#      "already matched" no longer mis-routed as a file-move failure
#      course matching uses fuzzy course_names_match()
# ─────────────────────────────────────────
class PDFVerifier:
    def __init__(self, excel_db):
        self.excel_db = excel_db
        self.lookup   = self.excel_db.get_lookup()

    def compare_name(self, expected, actual):
        return compare_name_variants(expected, actual)

    def verify(self, extracted_data):
        """
        Returns (row_idx, reasons_list).

        reasons_list == ["Matched"]  → success
        anything else                → failure details

        FIX summary vs original:
        - Duplicate end-date mismatch checks removed (appeared twice before)
        - course comparison now uses fuzzy course_names_match()
        - "already matched" returns early with a clear non-failure marker
          so the processing loop can skip without moving the file to /failed/
        """
        reasons    = []
        code       = normalize_code(extracted_data.get("code"))
        aadhaar    = normalize_aadhaar(extracted_data.get("aadhaar"))
        s_date     = extracted_data.get("start_date", "")
        e_date     = extracted_data.get("end_date", "")
        name       = extracted_data.get("name", "")
        scan_issue = extracted_data.get("scan_issue", "")

        # ── Scan quality ─────────────────────────────────────────
        if scan_issue:
            reasons.append("Document not clear")

        # ── Enrollment code lookup ───────────────────────────────
        if not code:
            if scan_issue:
                return None, ["Document not found", "Document not clear"]
            return None, ["Document not found"]

        if code not in self.lookup:
            return None, ["Document not found", "Enrollment code not found in Excel"]

        idx = self.lookup[code]
        row = self.excel_db.df.loc[idx]

        # ── Already processed guard ──────────────────────────────
        # Return a special sentinel so the engine skips without penalising
        if str(row.get("Match Status", "")).strip().lower() == "matched":
            return idx, ["Already matched"]   # engine handles this separately

        # ── Pull expected values ─────────────────────────────────
        ex_name    = normalize_text(row.get("Student Name",   ""))
        ex_aadhaar = normalize_aadhaar(row.get("Aadhaar Number", ""))
        ex_course  = normalize_text(row.get(self.excel_db.course_column, ""))
        ex_sd      = parse_date(row.get("Course Start Date", ""))
        ex_ed      = parse_date(row.get("Course End Date",   ""))

        ext_sd     = parse_date(s_date)
        ext_ed     = parse_date(e_date)
        ext_course = normalize_text(extracted_data.get("course_name", ""))

        # ── Name ─────────────────────────────────────────────────
        if not name and ex_name:
            reasons.append("Name missing or unclear")
        else:
            score = self.compare_name(ex_name, name)
            if score is not None and score < DEFAULT_NAME_MATCH_THRESHOLD:
                reasons.append(f"Name mismatch ({score}%)")

        # ── Aadhaar ──────────────────────────────────────────────
        if not aadhaar and ex_aadhaar:
            reasons.append("Aadhaar missing or unclear")
        elif aadhaar and ex_aadhaar and aadhaar != ex_aadhaar:
            reasons.append("Aadhaar mismatch")

        # ── Start date ───────────────────────────────────────────
        if not s_date and ex_sd:
            reasons.append("Start date missing or unclear")
        elif ext_sd and ex_sd and ext_sd != ex_sd:
            reasons.append("Course start date mismatch")
        elif (s_date and ex_sd and not ext_sd
              and normalize_text(s_date) != normalize_text(format_date(ex_sd))):
            reasons.append("Course start date mismatch")

        # ── End date (FIX: was duplicated in original) ───────────
        if not e_date and ex_ed:
            reasons.append("End date missing or unclear")
        elif ext_ed and ex_ed and ext_ed != ex_ed:
            reasons.append("Course end date mismatch")
        elif (e_date and ex_ed and not ext_ed
              and normalize_text(e_date) != normalize_text(format_date(ex_ed))):
            reasons.append("Course end date mismatch")

        # ── Course name (FIX: fuzzy matching, not exact equality) ─
        if ex_course and ext_course:
            if not course_names_match(ex_course, ext_course, threshold=70):
                reasons.append("Course name mismatch")
        elif ex_course and not ext_course:
            reasons.append("Course name missing or unclear")

        return idx, reasons if reasons else ["Matched"]


# ─────────────────────────────────────────
# Processing Engine
# FIX: "Already matched" is skipped (not failed)
#      fail-condition logic clarified
# ─────────────────────────────────────────
class ProcessingEngine(threading.Thread):
    def __init__(self, app, excel_path, pdf_folder, success_folder, failed_folder):
        super().__init__(daemon=True)
        self.app            = app
        self.excel_path     = os.path.abspath(excel_path)
        self.pdf_folder     = os.path.abspath(pdf_folder)
        self.success_folder = os.path.abspath(success_folder)
        self.failed_folder  = os.path.abspath(failed_folder)
        self.log_queue      = app.log_queue
        self.progress_queue = app.progress_queue
        self.stop_event     = threading.Event()
        logging.basicConfig(
            filename="processing.log",
            level=logging.INFO,
            format="%(asctime)s - %(levelname)s - %(message)s",
        )

    def run(self):
        try:
            self.process()
        except Exception as exc:
            self.log(f"Critical error: {exc}")
            logging.error(f"Critical error: {exc}")
            self.app.set_running(False)

    def process(self):
        self.log("Initialising verification engine …")
        excel_db  = ExcelDatabase(self.excel_path)
        extractor = PDFExtractor(poppler_path=POPPLER_PATH)
        verifier  = PDFVerifier(excel_db)

        files = sorted([
            f for f in os.listdir(self.pdf_folder)
            if Path(f).suffix.lower() in SUPPORTED_PDF_EXTENSIONS
        ])
        total     = len(files)
        processed = success = failed = 0
        seen_hashes: set = set()

        if total == 0:
            self.log("⚠  No PDF files found in the selected folder.")
            self.app.set_running(False)
            return

        self.log(f"Found {total} PDF file(s). Starting batch …")

        for file_name in files:
            if self.stop_event.is_set():
                break

            pdf_path = os.path.join(self.pdf_folder, file_name)
            processed += 1
            self.progress_queue.put((processed, total, success, failed))
            self.log(f"→  Processing [{processed}/{total}]: {file_name}")

            # ── Duplicate detection ──────────────────────────────
            h = file_hash(pdf_path)
            if h in seen_hashes:
                self.log("   ✗  Duplicate detected — skipping")
                failed += 1
                dup_folder = os.path.join(
                    os.path.dirname(self.failed_folder), "DUPLICATES"
                )
                self.move_file(pdf_path, dup_folder, f"DUPLICATE_{file_name}")
                continue
            seen_hashes.add(h)

            # ── Text extraction ──────────────────────────────────
            raw, scan_issue = extractor.extract_text(pdf_path)
            extracted = extractor.extract_fields(raw)
            extracted["scan_issue"] = scan_issue

            extracted_name = extracted.get("name") or ""
            self.log(
                f"   Extracted: code={extracted.get('code')}, "
                f"name={extracted_name[:28] if extracted_name else '-'}, "
                f"course={extracted.get('course_name', '')[:30]}"
            )
            if scan_issue:
                self.log(f"   ⚠  Scan remark: {scan_issue}")

            # ── Code check ──────────────────────────────────────
            if not extracted.get("code"):
                self.log("   ✗  Enrollment code missing — moved to failed")
                failed += 1
                self.move_file(pdf_path, self.failed_folder, f"FAILED_{file_name}")
                continue

            # ── Verify ──────────────────────────────────────────
            row_idx, result = verifier.verify(extracted)

            # Already-matched: skip silently (don't count as failed)
            if result == ["Already matched"]:
                self.log("   ⚠  Record already matched in Excel — skipping")
                continue

            # FIX: determine failure based on result content, not mixed conditions
            is_matched = result == ["Matched"]

            if row_idx is None or not is_matched:
                reason_text = "; ".join(result)
                self.log(f"   ✗  Failed: {reason_text}")
                failed += 1
                self.move_file(pdf_path, self.failed_folder, f"FAILED_{file_name}")
                if row_idx is not None:
                    excel_db.update_row(row_idx, extracted, "Failed", reason_text)
                else:
                    excel_db.append_failed_record(
                        extracted, "Failed", reason_text, source_file=file_name
                    )
                continue

            # ── Success path ─────────────────────────────────────
            self.log("   ✓  Matched successfully")
            success += 1
            row       = excel_db.df.loc[row_idx]
            norm_name = normalize_text(row.get("Student Name", "")).replace(" ", "_")[:32]
            new_name  = self.safe_filename(f"{extracted.get('code')}_{norm_name}.pdf")
            self.move_file(pdf_path, self.success_folder, new_name)
            excel_db.update_row(row_idx, extracted, "Matched", "")

        # ── Reports ──────────────────────────────────────────────
        rpt  = excel_db.save_report(os.path.dirname(self.excel_path))
        frpt = excel_db.export_failed(os.path.dirname(self.excel_path))
        self.log(f"Report saved → {rpt}")
        if frpt:
            self.log(f"Failed report → {frpt}")
        self.log("━━  Processing complete  ━━")
        self.app.set_counts(processed, success, failed)
        self.app.set_running(False)
        self.app.notify_completion(processed, success, failed)

    def safe_filename(self, value):
        for ch in r'<>:"/|?*':
            value = value.replace(ch, "_")
        return value

    def move_file(self, src, dst_folder, file_name):
        src = os.path.abspath(src)
        ensure_folder(dst_folder)
        dest = os.path.join(dst_folder, file_name)
        base, ext = os.path.splitext(dest)
        counter = 1
        while os.path.exists(dest):
            dest = f"{base}_{counter}{ext}"
            counter += 1
        try:
            shutil.copy2(src, dest)
            self.log(f"   Copied → {dest}")
        except Exception as exc:
            self.log(f"   Copy error: {exc}")

    def log(self, msg):
        self.log_queue.put(msg)


# ═══════════════════════════════════════════════════════════════
#  UI LAYER  (unchanged from original)
# ═══════════════════════════════════════════════════════════════

def hex_to_rgb(h):
    h = h.lstrip("#")
    return tuple(int(h[i:i+2], 16) for i in (0, 2, 4))

def make_gradient_image(w, h, c1, c2, vertical=True):
    img = Image.new("RGB", (w, h))
    r1, g1, b1 = hex_to_rgb(c1)
    r2, g2, b2 = hex_to_rgb(c2)
    for i in range(h if vertical else w):
        t = i / max(h-1, 1) if vertical else i / max(w-1, 1)
        r = int(r1 + (r2-r1)*t)
        g = int(g1 + (g2-g1)*t)
        b = int(b1 + (b2-b1)*t)
        if vertical:
            img.paste((r, g, b), (0, i, w, i+1))
        else:
            img.paste((r, g, b), (i, 0, i+1, h))
    return img


class AnimatedCounter:
    def __init__(self, label_widget, duration_ms=600, steps=20):
        self.label    = label_widget
        self.duration = duration_ms
        self.steps    = steps
        self._current = 0
        self._target  = 0
        self._job     = None

    def set_value(self, new_val):
        if self._job:
            self.label.after_cancel(self._job)
        self._target = new_val
        self._animate(self._current, new_val, self.steps)

    def _animate(self, start, end, remaining):
        if remaining <= 0 or start == end:
            self._current = end
            self.label.configure(text=str(end))
            return
        step = (end - start) / remaining
        nxt  = int(start + step)
        self._current = nxt
        self.label.configure(text=str(nxt))
        delay    = self.duration // self.steps
        self._job = self.label.after(
            delay, lambda: self._animate(nxt, end, remaining-1)
        )


class PulsingDot(tk.Canvas):
    def __init__(self, parent, color=C["success"], size=10, **kw):
        super().__init__(parent, width=size, height=size,
                         bg=parent.cget("bg"), highlightthickness=0, **kw)
        self.color  = color
        self.size   = size
        self._phase = 0
        self._dot   = None
        self._draw()
        self._animate()

    def _draw(self):
        s = self.size
        α = 0.55 + 0.45 * math.sin(self._phase)
        r, g, b = hex_to_rgb(self.color)
        c = "#{:02x}{:02x}{:02x}".format(int(r*α), int(g*α), int(b*α))
        self.delete("all")
        m = 2
        self.create_oval(m, m, s-m, s-m, fill=c, outline="")

    def _animate(self):
        self._phase += 0.18
        self._draw()
        self.after(60, self._animate)

    def set_color(self, color):
        self.color = color


class GlowButton(tk.Canvas):
    def __init__(self, parent, text, command, width=160, height=38,
                 bg_color=C["accent"], text_color=C["text"], font=FONT_BOLD,
                 icon="", corner_radius=8, **kw):
        super().__init__(parent, width=width, height=height,
                         bg=parent.cget("bg"), highlightthickness=0,
                         cursor="hand2", **kw)
        self.command       = command
        self._text         = text
        self._icon         = icon
        self._bg_color     = bg_color
        self._text_color   = text_color
        self._font         = font
        self._corner       = corner_radius
        self._hover        = False
        self._width, self._height = width, height
        self._draw()
        self.bind("<Enter>",    self._on_enter)
        self.bind("<Leave>",    self._on_leave)
        self.bind("<Button-1>", self._on_click)

    def _rounded_rect(self, x1, y1, x2, y2, r, **kw):
        pts = [x1+r, y1, x2-r, y1, x2, y1, x2, y1+r, x2, y2-r, x2, y2,
               x2-r, y2, x1+r, y2, x1, y2, x1, y2-r, x1, y1+r, x1, y1]
        return self.create_polygon(pts, smooth=True, **kw)

    def _draw(self):
        self.delete("all")
        w, h = self._width, self._height
        r, g, b = hex_to_rgb(self._bg_color)
        if self._hover:
            factor = 1.2
            r = min(255, int(r*factor))
            g = min(255, int(g*factor))
            b = min(255, int(b*factor))
        fill = "#{:02x}{:02x}{:02x}".format(r, g, b)
        if self._hover:
            for i in range(4, 0, -1):
                alpha_fill = "#{:02x}{:02x}{:02x}".format(
                    min(255, r//2), min(255, g//2), min(255, b//2))
                self._rounded_rect(i, i, w-i, h-i, self._corner,
                                   fill=alpha_fill, outline="")
        self._rounded_rect(0, 0, w, h, self._corner, fill=fill, outline="")
        label = f"{self._icon}  {self._text}" if self._icon else self._text
        self.create_text(w//2, h//2, text=label, fill=self._text_color,
                         font=self._font, anchor="center")

    def _on_enter(self, e): self._hover = True;  self._draw()
    def _on_leave(self, e): self._hover = False; self._draw()
    def _on_click(self, e):
        if self.command:
            self.command()

    def configure_state(self, state):
        if state == "disabled":
            self._bg_color = C["text_muted"]
            self.config(cursor="")
        else:
            self._bg_color = C["accent"]
            self.config(cursor="hand2")
        self._draw()


class ModernCard(tk.Frame):
    def __init__(self, parent, title="", icon="", **kw):
        super().__init__(parent, bg=C["card"], **kw)
        if title:
            hdr = tk.Frame(self, bg=C["card"])
            hdr.pack(fill="x", padx=PAD, pady=(PAD, 6))
            if icon:
                tk.Label(hdr, text=icon, bg=C["card"], fg=C["accent"],
                         font=("Segoe UI Emoji", 11)).pack(side="left", padx=(0, 6))
            tk.Label(hdr, text=title, bg=C["card"], fg=C["text"],
                     font=FONT_BOLD).pack(side="left")
            tk.Frame(self, bg=C["border_subtle"], height=1).pack(
                fill="x", padx=PAD, pady=(0, 6))


class StatCard(tk.Frame):
    def __init__(self, parent, label, color, icon="", **kw):
        super().__init__(parent, bg=C["card"], padx=PAD, pady=14, **kw)
        top = tk.Frame(self, bg=C["card"])
        top.pack(fill="x")
        tk.Label(top, text=icon, bg=C["card"], fg=color,
                 font=("Segoe UI Emoji", 16)).pack(side="left")
        tk.Label(top, text=label, bg=C["card"], fg=C["text_sec"],
                 font=("Segoe UI", 9)).pack(side="left", padx=(6, 0))
        self.value_lbl = tk.Label(self, text="0", bg=C["card"], fg=color,
                                  font=("Segoe UI Light", 30))
        self.value_lbl.pack(anchor="w")
        self.counter = AnimatedCounter(self.value_lbl)

    def set_value(self, v):
        self.counter.set_value(v)


class PathSelector(tk.Frame):
    def __init__(self, parent, label, variable, browse_cmd,
                 browse_type="folder", drop_enabled=False, **kw):
        super().__init__(parent, bg=C["card"], **kw)
        tk.Label(self, text=label, bg=C["card"], fg=C["text_sec"],
                 font=("Segoe UI", 9)).pack(anchor="w", padx=2, pady=(0, 3))

        row = tk.Frame(self, bg=C["card"])
        row.pack(fill="x")

        entry = tk.Entry(row, textvariable=variable, bg=C["surface"],
                         fg=C["text"], insertbackground=C["accent"],
                         relief="flat", font=FONT_BODY, bd=0)
        entry.pack(side="left", fill="x", expand=True, ipady=7, ipadx=8)

        btn = tk.Button(row, text="Browse", command=browse_cmd,
                        bg=C["border"], fg=C["text"], relief="flat",
                        font=("Segoe UI", 9), padx=12, cursor="hand2",
                        activebackground=C["accent"], activeforeground=C["text"])
        btn.pack(side="left", padx=(4, 0))

        if drop_enabled and dnd_available:
            try:
                entry.drop_target_register(DND_FILES)  # type: ignore[attr-defined]
                entry.dnd_bind("<<Drop>>", browse_cmd)  # type: ignore[attr-defined]
            except Exception:
                pass

        tk.Frame(self, bg=C["border"], height=1).pack(fill="x", pady=(4, 0))


class TerminalConsole(tk.Frame):
    def __init__(self, parent, **kw):
        super().__init__(parent, bg=C["surface"], **kw)
        hdr = tk.Frame(self, bg="#060b16", pady=6, padx=PAD)
        hdr.pack(fill="x")
        for d in [C["error"], C["warn"], C["success"]]:
            tk.Canvas(hdr, width=9, height=9, bg="#060b16",
                      highlightthickness=0).pack(side="left", padx=2)
        tk.Label(hdr, text="Activity Log", bg="#060b16",
                 fg=C["text_sec"], font=("Segoe UI", 9)).pack(side="left", padx=(10, 0))

        self.text = tk.Text(
            self, height=12, wrap="word",
            bg=C["surface"], fg="#a8d5ff",
            insertbackground=C["accent"],
            font=FONT_MONO, bd=0, relief="flat",
            selectbackground=C["border"],
            state="disabled",
        )
        self.text.pack(fill="both", expand=True, padx=1, pady=1)

        sb = ttk.Scrollbar(self, orient="vertical", command=self.text.yview)
        sb.place(relx=1, rely=0, relheight=1, anchor="ne")
        self.text.configure(yscrollcommand=sb.set)

        self.text.tag_configure("ts",      foreground=C["text_muted"], font=FONT_MONO)
        self.text.tag_configure("ok",      foreground=C["success"])
        self.text.tag_configure("fail",    foreground=C["error"])
        self.text.tag_configure("warn",    foreground=C["warn"])
        self.text.tag_configure("info",    foreground="#a8d5ff")
        self.text.tag_configure("section", foreground=C["accent"],
                                font=("Consolas", 9, "bold"))

    def append(self, message):
        self.text.configure(state="normal")
        ts = dt.now().strftime("%H:%M:%S")
        self.text.insert(tk.END, f"[{ts}] ", "ts")
        tag = "info"
        if "✓" in message or "Matched" in message:         tag = "ok"
        elif "✗" in message or "Failed" in message \
                or "error" in message.lower():              tag = "fail"
        elif "⚠" in message or "Warning" in message:       tag = "warn"
        elif "━━" in message:                               tag = "section"
        self.text.insert(tk.END, message + "\n", tag)
        self.text.configure(state="disabled")
        self.text.see(tk.END)

    def clear(self):
        self.text.configure(state="normal")
        self.text.delete("1.0", tk.END)
        self.text.configure(state="disabled")


class SplashScreen:
    def __init__(self, parent):
        self.win = tk.Toplevel(parent)
        self.win.overrideredirect(True)
        w, h = 480, 280
        sw = parent.winfo_screenwidth()
        sh = parent.winfo_screenheight()
        self.win.geometry(f"{w}x{h}+{(sw-w)//2}+{(sh-h)//2}")
        self.win.attributes("-topmost", True)
        self.win.configure(bg=C["bg"])

        cv = tk.Canvas(self.win, width=w, height=h,
                       bg=C["bg"], highlightthickness=0)
        cv.pack(fill="both", expand=True)
        for i in range(4):
            r, g, b = hex_to_rgb(C["accent"])
            alpha = 1.0 - i*0.22
            c = "#{:02x}{:02x}{:02x}".format(
                int(r*alpha), int(g*alpha), int(b*alpha))
            cv.create_rectangle(0, i, w, i+1, fill=c, outline="")

        cv.create_text(w//2, 80,  text="⬡",         fill=C["accent"],
                       font=("Segoe UI Emoji", 36), anchor="center")
        cv.create_text(w//2, 140, text=APP_NAME,     fill=C["text"],
                       font=("Segoe UI Light", 22), anchor="center")
        cv.create_text(w//2, 170, text=APP_TAGLINE,  fill=C["text_sec"],
                       font=("Segoe UI", 10),        anchor="center")

        self.bar = cv.create_rectangle(40, 220, 40, 236,
                                       fill=C["accent"], outline="")
        self.cv  = cv
        self.w   = w
        self._progress = 0
        self._animate()

    def _animate(self):
        if self._progress >= self.w - 80:
            self.win.destroy()
            return
        self._progress += 12
        self.cv.coords(self.bar, 40, 220, 40+self._progress, 236)
        self.win.after(20, self._animate)


class ToastNotification:
    def __init__(self, parent, message, kind="info", duration=3500):
        colors = {"info": C["accent"], "success": C["success"],
                  "error": C["error"],  "warn":    C["warn"]}
        icons  = {"info": "ℹ", "success": "✓", "error": "✗", "warn": "⚠"}
        color  = colors.get(kind, C["accent"])
        icon   = icons.get(kind, "ℹ")

        self.win = tk.Toplevel(parent)
        self.win.overrideredirect(True)
        self.win.attributes("-topmost", True)

        sw = parent.winfo_screenwidth()
        w, h = 340, 56
        self.win.geometry(
            f"{w}x{h}+{sw-w-24}+{parent.winfo_screenheight()-180}"
        )
        self.win.configure(bg=C["card"])

        tk.Label(self.win, text=icon, bg=color, fg="white",
                 font=("Segoe UI", 14), width=2).pack(side="left", fill="y")
        tk.Label(self.win, text=message, bg=C["card"], fg=C["text"],
                 font=FONT_BODY, wraplength=260, justify="left").pack(
                     side="left", padx=12)
        self.win.after(duration, self._fade)

    def _fade(self):
        try:
            self.win.destroy()
        except Exception:
            pass


class SidebarItem(tk.Frame):
    def __init__(self, parent, label, icon, command, active=False, **kw):
        super().__init__(
            parent,
            bg=C["sidebar_active"] if active else C["sidebar"],
            cursor="hand2", pady=0, **kw,
        )
        self._active  = active
        self._command = command

        accent_bar = tk.Frame(self, bg=C["accent"] if active else C["sidebar"],
                              width=3)
        accent_bar.pack(side="left", fill="y")
        self._bar = accent_bar

        inner = tk.Frame(self, bg=self.cget("bg"), padx=12, pady=11)
        inner.pack(side="left", fill="x", expand=True)

        self._icon_lbl = tk.Label(
            inner, text=icon, bg=inner.cget("bg"),
            fg=C["accent"] if active else C["text_sec"],
            font=("Segoe UI Emoji", 13),
        )
        self._icon_lbl.pack(side="left", padx=(0, 8))

        self._text_lbl = tk.Label(
            inner, text=label, bg=inner.cget("bg"),
            fg=C["text"] if active else C["text_sec"],
            font=FONT_BOLD if active else FONT_BODY,
        )
        self._text_lbl.pack(side="left")

        for w in [self, inner, self._icon_lbl, self._text_lbl]:
            w.bind("<Button-1>", self._click)
            w.bind("<Enter>",    self._hover_on)
            w.bind("<Leave>",    self._hover_off)

    def _click(self, e):
        if self._command:
            self._command()

    def _hover_on(self, e):
        if not self._active:
            self.configure(bg=C["sidebar_hover"])

    def _hover_off(self, e):
        if not self._active:
            self.configure(bg=C["sidebar"])

    def set_active(self, val):
        self._active = val
        bg = C["sidebar_active"] if val else C["sidebar"]
        self.configure(bg=bg)
        self._bar.configure(bg=C["accent"] if val else C["sidebar"])


# ─────────────────────────────────────────
# Main Application
# ─────────────────────────────────────────
class DocVerifyApp:
    def __init__(self, root):
        self.root = root
        self.root.title(f"{APP_NAME} — {APP_TAGLINE}")
        self.root.geometry("1200x780")
        self.root.minsize(1080, 680)
        self.root.configure(bg=C["bg"])

        if ctk_available:
            ctk.set_appearance_mode("Dark")

        self.log_queue      = queue.Queue()
        self.progress_queue = queue.Queue()
        self.process_thread = None
        self.is_running     = False
        self._dark_mode     = True

        self.excel_path     = tk.StringVar()
        self.pdf_folder     = tk.StringVar()
        self.success_folder = tk.StringVar()
        self.failed_folder  = tk.StringVar()
        self.status_text    = tk.StringVar(value="Ready")
        self.search_var     = tk.StringVar()
        self._selected_preview_file = None

        self._counters   = {}
        self._stat_cards = {}

        self._build_layout()
        self._show_page("verify")
        self.root.after(200, self._poll_queues)
        SplashScreen(self.root)

    def _build_layout(self):
        self._build_topbar()
        body = tk.Frame(self.root, bg=C["bg"])
        body.pack(fill="both", expand=True)
        self._build_sidebar(body)
        self.content = tk.Frame(body, bg=C["bg"])
        self.content.pack(side="left", fill="both", expand=True,
                          padx=PAD, pady=PAD)
        self.pages = {}
        self._build_verify_page()
        self._build_search_page()
        self._build_settings_page()

    def _build_topbar(self):
        bar = tk.Frame(self.root, bg=C["sidebar"], height=52)
        bar.pack(fill="x", side="top")
        bar.pack_propagate(False)

        logo_frame = tk.Frame(bar, bg=C["sidebar"], width=220)
        logo_frame.pack(side="left", fill="y")
        logo_frame.pack_propagate(False)
        tk.Label(logo_frame, text="⬡", bg=C["sidebar"], fg=C["accent"],
                 font=("Segoe UI Emoji", 18)).pack(side="left",
                                                    padx=(16, 6), pady=14)
        tk.Label(logo_frame, text=APP_NAME, bg=C["sidebar"], fg=C["text"],
                 font=("Segoe UI Semibold", 12)).pack(side="left")

        right = tk.Frame(bar, bg=C["sidebar"])
        right.pack(side="right", padx=16, fill="y")

        self._status_dot = PulsingDot(right, color=C["text_muted"], size=10)
        self._status_dot.pack(side="left", pady=20, padx=(0, 6))
        self._status_lbl = tk.Label(right, textvariable=self.status_text,
                                    bg=C["sidebar"], fg=C["text_sec"],
                                    font=("Segoe UI", 9))
        self._status_lbl.pack(side="left", pady=20)
        tk.Label(right, text=f"v{APP_VERSION}", bg=C["sidebar"],
                 fg=C["text_muted"], font=("Segoe UI", 8)).pack(
                     side="left", padx=(16, 0))

        tk.Frame(self.root, bg=C["border_subtle"], height=1).pack(fill="x")

    def _build_sidebar(self, parent):
        sidebar = tk.Frame(parent, bg=C["sidebar"], width=220)
        sidebar.pack(side="left", fill="y")
        sidebar.pack_propagate(False)
        tk.Frame(sidebar, bg=C["border_subtle"], height=1).pack(
            fill="x", pady=(8, 0))

        self._sidebar_items = {}
        nav_items = [
            ("verify",   "Verification",   "📋"),
            ("search",   "Search Records", "🔍"),
            ("settings", "Settings",       "⚙"),
        ]
        for key, label, icon in nav_items:
            item = SidebarItem(sidebar, label, icon,
                               command=lambda k=key: self._show_page(k))
            item.pack(fill="x")
            self._sidebar_items[key] = item

        footer = tk.Frame(sidebar, bg=C["sidebar"])
        footer.pack(side="bottom", fill="x", pady=12, padx=PAD)
        tk.Frame(footer, bg=C["border_subtle"], height=1).pack(
            fill="x", pady=(0, 8))
        tk.Label(footer, text=APP_TAGLINE, bg=C["sidebar"],
                 fg=C["text_muted"], font=("Segoe UI", 8),
                 wraplength=180, justify="left").pack(anchor="w")

    def _show_page(self, key):
        for k, frame in self.pages.items():
            frame.pack_forget()
        if key in self.pages:
            self.pages[key].pack(fill="both", expand=True)
        for k, item in self._sidebar_items.items():
            item.set_active(k == key)

    # ── Verify page ──────────────────────────────────────────────
    def _build_verify_page(self):
        page = tk.Frame(self.content, bg=C["bg"])
        self.pages["verify"] = page

        th = tk.Frame(page, bg=C["bg"])
        th.pack(fill="x", pady=(0, PAD))
        tk.Label(th, text="Verification Dashboard", bg=C["bg"],
                 fg=C["text"], font=FONT_HERO).pack(side="left")
        tk.Label(th, text="AI-powered batch PDF matching", bg=C["bg"],
                 fg=C["text_sec"], font=FONT_BODY).pack(
                     side="left", padx=(12, 0), anchor="s", pady=(0, 5))

        stats_row = tk.Frame(page, bg=C["bg"])
        stats_row.pack(fill="x", pady=(0, PAD))
        stat_defs = [
            ("processed", "Processed",  C["cyan"],    "📁"),
            ("success",   "Matched",    C["success"], "✓"),
            ("failed",    "Failed",     C["error"],   "✗"),
            ("remaining", "Remaining",  C["warn"],    "⏳"),
        ]
        for key, lbl, color, icon in stat_defs:
            card = StatCard(stats_row, lbl, color, icon)
            card.pack(side="left", fill="x", expand=True, padx=(0, 8))
            self._stat_cards[key] = card

        cols = tk.Frame(page, bg=C["bg"])
        cols.pack(fill="both", expand=True)
        cols.columnconfigure(0, weight=3)
        cols.columnconfigure(1, weight=2)

        left = tk.Frame(cols, bg=C["bg"])
        left.grid(row=0, column=0, sticky="nsew", padx=(0, PAD))
        self._build_file_config(left)
        self._build_progress_section(left)
        self._build_console_section(left)

        right = tk.Frame(cols, bg=C["bg"])
        right.grid(row=0, column=1, sticky="nsew")
        self._build_preview_section(right)

    def _build_file_config(self, parent):
        card = ModernCard(parent, "Configuration", "⚙")
        card.pack(fill="x", pady=(0, PAD))
        body = tk.Frame(card, bg=C["card"])
        body.pack(fill="x", padx=PAD, pady=(0, PAD))

        rows = [
            ("Excel Database",  self.excel_path,     self.browse_excel,   "file"),
            ("PDF Source",      self.pdf_folder,      self.browse_pdf,     "folder"),
            ("Success Output",  self.success_folder,  self.browse_success, "folder"),
            ("Failed Output",   self.failed_folder,   self.browse_failed,  "folder"),
        ]
        for label, var, cmd, kind in rows:
            PathSelector(body, label, var, cmd, browse_type=kind).pack(
                fill="x", pady=(0, 10))

        btn_row = tk.Frame(card, bg=C["card"])
        btn_row.pack(fill="x", padx=PAD, pady=(0, PAD))
        self._start_btn = GlowButton(btn_row, "▶  Start Verification",
                                     self.start_processing, width=220, height=40,
                                     bg_color=C["accent"])
        self._start_btn.pack(side="left")
        self._stop_btn = GlowButton(btn_row, "■  Stop",
                                    self.stop_processing, width=100, height=40,
                                    bg_color=C["error"])
        self._stop_btn.pack(side="left", padx=(10, 0))

    def _build_progress_section(self, parent):
        card = ModernCard(parent, "Progress", "📊")
        card.pack(fill="x", pady=(0, PAD))
        body = tk.Frame(card, bg=C["card"], padx=PAD)
        body.pack(fill="x", pady=(0, PAD))

        pb_outer = tk.Frame(body, bg=C["surface"], height=8)
        pb_outer.pack(fill="x", pady=(0, 8))
        self._progress_inner = tk.Frame(pb_outer, bg=C["accent"], height=8, width=0)
        self._progress_inner.place(x=0, y=0, height=8)
        self._pb_container = pb_outer

        pct_row = tk.Frame(body, bg=C["card"])
        pct_row.pack(fill="x")
        self._pct_lbl = tk.Label(pct_row, text="0%", bg=C["card"],
                                 fg=C["accent"], font=("Segoe UI Light", 28))
        self._pct_lbl.pack(side="left")
        self._cur_file_lbl = tk.Label(pct_row, text="No file being processed",
                                      bg=C["card"], fg=C["text_sec"],
                                      font=("Segoe UI", 9), wraplength=280,
                                      justify="left")
        self._cur_file_lbl.pack(side="left", padx=(12, 0), anchor="s", pady=(0, 6))

    def _build_console_section(self, parent):
        card = ModernCard(parent, "Activity Log", "💻")
        card.pack(fill="both", expand=True)
        self.console = TerminalConsole(card)
        self.console.pack(fill="both", expand=True, padx=PAD, pady=(0, PAD))

    def _build_preview_section(self, parent):
        card = ModernCard(parent, "PDF Preview", "🗒")
        card.pack(fill="both", expand=True)

        ctrl = tk.Frame(card, bg=C["card"], padx=PAD)
        ctrl.pack(fill="x", pady=(0, 8))
        GlowButton(ctrl, "Refresh Lists", self.refresh_preview_lists,
                   width=140, height=34, bg_color=C["cyan"]).pack(side="left")
        GlowButton(ctrl, "Preview Selected", self.preview_selected_pdf,
                   width=140, height=34, bg_color=C["accent"]).pack(
                       side="left", padx=(8, 0))
        GlowButton(ctrl, "Open Output", self.open_output_folder,
                   width=140, height=34, bg_color=C["card_hover"]).pack(
                       side="left", padx=(8, 0))

        content = tk.Frame(card, bg=C["card"])
        content.pack(fill="both", expand=True, padx=PAD, pady=(0, PAD))
        content.columnconfigure(0, weight=1)
        content.columnconfigure(1, weight=1)

        left_panel = tk.Frame(content, bg=C["card"])
        left_panel.grid(row=0, column=0, sticky="nsew", padx=(0, 8), pady=(0, 8))
        tk.Label(left_panel, text="Matched PDFs", bg=C["card"],
                 fg=C["text"], font=FONT_BOLD).pack(anchor="w")
        self._success_list = tk.Listbox(
            left_panel, bg=C["surface"], fg=C["text"],
            selectbackground=C["accent"], bd=0, relief="flat", activestyle="none")
        self._success_list.pack(fill="both", expand=True, pady=(8, 0))
        self._success_list.bind("<<ListboxSelect>>",
                                lambda e: self._on_preview_select("success"))
        s_scroll = ttk.Scrollbar(left_panel, orient="vertical",
                                 command=self._success_list.yview)
        s_scroll.place(relx=1, rely=0, relheight=1, anchor="ne")
        self._success_list.configure(yscrollcommand=s_scroll.set)

        right_panel = tk.Frame(content, bg=C["card"])
        right_panel.grid(row=0, column=1, sticky="nsew", pady=(0, 8))
        tk.Label(right_panel, text="Failed PDFs", bg=C["card"],
                 fg=C["text"], font=FONT_BOLD).pack(anchor="w")
        self._failed_list = tk.Listbox(
            right_panel, bg=C["surface"], fg=C["text"],
            selectbackground=C["accent"], bd=0, relief="flat", activestyle="none")
        self._failed_list.pack(fill="both", expand=True, pady=(8, 0))
        self._failed_list.bind("<<ListboxSelect>>",
                               lambda e: self._on_preview_select("failed"))
        f_scroll = ttk.Scrollbar(right_panel, orient="vertical",
                                 command=self._failed_list.yview)
        f_scroll.place(relx=1, rely=0, relheight=1, anchor="ne")
        self._failed_list.configure(yscrollcommand=f_scroll.set)

        self.preview_canvas = tk.Label(
            card,
            text="Select a matched or failed PDF from the lists to preview",
            bg=C["surface"], fg=C["text_sec"],
            font=("Segoe UI", 10), anchor="center",
        )
        self.preview_canvas.pack(fill="both", expand=True, padx=PAD, pady=(0, PAD))

    # ── Search page ──────────────────────────────────────────────
    def _build_search_page(self):
        page = tk.Frame(self.content, bg=C["bg"])
        self.pages["search"] = page

        th = tk.Frame(page, bg=C["bg"])
        th.pack(fill="x", pady=(0, PAD))
        tk.Label(th, text="Search Records", bg=C["bg"],
                 fg=C["text"], font=FONT_HERO).pack(side="left")

        card = ModernCard(page, icon="🔍")
        card.pack(fill="both", expand=True)

        search_row = tk.Frame(card, bg=C["card"], padx=PAD)
        search_row.pack(fill="x", pady=(0, 10))
        entry = tk.Entry(search_row, textvariable=self.search_var,
                         bg=C["surface"], fg=C["text"],
                         insertbackground=C["accent"], relief="flat",
                         font=FONT_LARGE, bd=0)
        entry.pack(side="left", fill="x", expand=True, ipady=9, ipadx=10)
        entry.bind("<Return>", lambda e: self.search_records())
        GlowButton(search_row, "Search", self.search_records,
                   width=110, height=38).pack(side="left", padx=(8, 0))

        tk.Label(card, text="Search by Code, Name, or Aadhaar Number",
                 bg=C["card"], fg=C["text_muted"],
                 font=("Segoe UI", 9)).pack(anchor="w", padx=PAD, pady=(0, 8))
        tk.Frame(card, bg=C["border_subtle"], height=1).pack(fill="x", padx=PAD)

        self.search_results = tk.Text(
            card, height=26, wrap="word",
            bg=C["surface"], fg=C["text"],
            insertbackground=C["accent"],
            font=("Consolas", 10), bd=0, relief="flat",
            selectbackground=C["border"],
            state="disabled",
        )
        self.search_results.pack(fill="both", expand=True,
                                 padx=PAD, pady=(8, PAD))
        self.search_results.tag_configure("header", foreground=C["accent"],
                                          font=("Consolas", 10, "bold"))
        self.search_results.tag_configure("ok",     foreground=C["success"])
        self.search_results.tag_configure("fail",   foreground=C["error"])
        self.search_results.tag_configure("muted",  foreground=C["text_sec"])
        self.search_results.tag_configure("sep",    foreground=C["border"])

    # ── Settings page ────────────────────────────────────────────
    def _build_settings_page(self):
        page = tk.Frame(self.content, bg=C["bg"])
        self.pages["settings"] = page

        th = tk.Frame(page, bg=C["bg"])
        th.pack(fill="x", pady=(0, PAD))
        tk.Label(th, text="Settings", bg=C["bg"],
                 fg=C["text"], font=FONT_HERO).pack(side="left")

        card = ModernCard(page, "OCR & Engine Configuration", "🛠")
        card.pack(fill="x", pady=(0, PAD))
        grid = tk.Frame(card, bg=C["card"], padx=PAD)
        grid.pack(fill="x", pady=(0, PAD))
        grid.columnconfigure(1, weight=1)

        settings = [
            ("Tesseract Path",              TESSERACT_CMD),
            ("Poppler Path",                POPPLER_PATH),
            ("Name Match Threshold (%)",    str(DEFAULT_NAME_MATCH_THRESHOLD)),
        ]
        self._setting_vars = {}
        for i, (lbl, val) in enumerate(settings):
            tk.Label(grid, text=lbl, bg=C["card"], fg=C["text_sec"],
                     font=FONT_BODY).grid(row=i, column=0, sticky="w", pady=6)
            v = tk.StringVar(value=val)
            self._setting_vars[lbl] = v
            entry = tk.Entry(grid, textvariable=v, bg=C["surface"],
                             fg=C["text"], insertbackground=C["accent"],
                             relief="flat", font=FONT_BODY, bd=0)
            entry.grid(row=i, column=1, sticky="ew", padx=(12, 0), ipady=6)

        GlowButton(card, "Apply Settings", self._apply_settings,
                   width=160, height=36).pack(anchor="w", padx=PAD,
                                               pady=(0, PAD))

        about = ModernCard(page, "About", "ℹ")
        about.pack(fill="x")
        info = [
            (APP_NAME,    APP_TAGLINE),
            ("Version",   APP_VERSION),
            ("Framework", "CustomTkinter + Tkinter"),
            ("OCR",       "Tesseract + pdfplumber"),
        ]
        body = tk.Frame(about, bg=C["card"], padx=PAD)
        body.pack(fill="x", pady=(0, PAD))
        for k, v in info:
            row = tk.Frame(body, bg=C["card"])
            row.pack(fill="x", pady=2)
            tk.Label(row, text=k, bg=C["card"], fg=C["text_sec"],
                     font=FONT_BODY, width=18, anchor="w").pack(side="left")
            tk.Label(row, text=v, bg=C["card"], fg=C["text"],
                     font=FONT_BODY, anchor="w").pack(side="left")

    def _apply_settings(self):
        global TESSERACT_CMD, POPPLER_PATH, DEFAULT_NAME_MATCH_THRESHOLD
        try:
            TESSERACT_CMD = self._setting_vars["Tesseract Path"].get()
            POPPLER_PATH  = self._setting_vars["Poppler Path"].get()
            DEFAULT_NAME_MATCH_THRESHOLD = int(
                self._setting_vars["Name Match Threshold (%)"].get()
            )
            pytesseract.pytesseract.tesseract_cmd = TESSERACT_CMD
            ToastNotification(self.root, "Settings applied successfully", "success")
        except Exception as exc:
            ToastNotification(self.root, f"Settings error: {exc}", "error")

    # ── Browse helpers ───────────────────────────────────────────
    def browse_excel(self):
        p = filedialog.askopenfilename(
            filetypes=[("Excel Files", "*.xlsx *.xls")])
        if p:
            self.excel_path.set(p)

    def browse_pdf(self):
        p = filedialog.askdirectory()
        if p:
            self.pdf_folder.set(p)

    def browse_success(self):
        p = filedialog.askdirectory()
        if p:
            self.success_folder.set(p)
            self.refresh_preview_lists()

    def browse_failed(self):
        p = filedialog.askdirectory()
        if p:
            self.failed_folder.set(p)
            self.refresh_preview_lists()

    # ── Processing ───────────────────────────────────────────────
    def start_processing(self):
        if self.is_running:
            return
        if not self.excel_path.get() or not os.path.isfile(self.excel_path.get()):
            ToastNotification(self.root, "Select a valid Excel file first", "warn")
            return
        if not self.pdf_folder.get() or not os.path.isdir(self.pdf_folder.get()):
            ToastNotification(self.root, "Select a valid PDF source folder", "warn")
            return
        if not self.success_folder.get() or not os.path.isdir(self.success_folder.get()):
            ToastNotification(self.root, "Select a valid success output folder", "warn")
            return
        if not self.failed_folder.get() or not os.path.isdir(self.failed_folder.get()):
            ToastNotification(self.root, "Select a valid failed output folder", "warn")
            return

        self.console.clear()
        self.set_running(True)
        self._update_progress(0, 1, 0, 0)
        self.process_thread = ProcessingEngine(
            app=self,
            excel_path=self.excel_path.get(),
            pdf_folder=self.pdf_folder.get(),
            success_folder=self.success_folder.get(),
            failed_folder=self.failed_folder.get(),
        )
        self.process_thread.start()
        ToastNotification(self.root, "Verification batch started", "info")

    def stop_processing(self):
        if self.process_thread and self.is_running:
            self.process_thread.stop_event.set()
            ToastNotification(self.root, "Stop signal sent …", "warn")

    def set_running(self, val):
        self.is_running = val
        if val:
            self.status_text.set("Processing …")
            self._status_dot.set_color(C["warn"])
            self._start_btn.configure_state("disabled")
        else:
            self.status_text.set("Ready")
            self._status_dot.set_color(C["success"])
            self._start_btn.configure_state("normal")

    def _update_progress(self, processed, total, success, failed):
        pct = int((processed / total) * 100) if total else 0
        self._pct_lbl.configure(text=f"{pct}%")
        self.root.update_idletasks()
        full = self._pb_container.winfo_width()
        self._progress_inner.place(
            x=0, y=0, width=int(full*(pct/100)), height=8)
        for key, val in [("processed", processed), ("success",   success),
                         ("failed",    failed),     ("remaining", max(0, total-processed))]:
            self._stat_cards[key].set_value(val)

    def set_counts(self, p, s, f):
        self._update_progress(p, p, s, f)

    def notify_completion(self, total, success, failed):
        try:
            if platform.system() == "Windows":
                import winsound
                winsound.MessageBeep(winsound.MB_ICONASTERISK)
        except Exception:
            pass
        ToastNotification(self.root,
                          f"Done — {success} matched, {failed} failed", "success")
        messagebox.showinfo(
            "Complete",
            f"Processing complete.\n\nTotal: {total}\n"
            f"Matched: {success}\nFailed: {failed}",
        )

    def _poll_queues(self):
        try:
            while True:
                msg = self.log_queue.get_nowait()
                self.console.append(msg)
                if "Processing [" in msg:
                    fname = msg.split("]: ")[-1] if "]: " in msg else msg
                    self._cur_file_lbl.configure(text=fname[:60])
        except queue.Empty:
            pass

        try:
            while True:
                processed, total, success, failed = self.progress_queue.get_nowait()
                self._update_progress(processed, total, success, failed)
        except queue.Empty:
            pass

        self.root.after(150, self._poll_queues)

    # ── Preview helpers ──────────────────────────────────────────
    def refresh_preview_lists(self):
        self._success_list.delete(0, tk.END)
        self._failed_list.delete(0, tk.END)
        self._selected_preview_file = None
        success_dir = self.success_folder.get()
        failed_dir  = self.failed_folder.get()

        if success_dir and os.path.isdir(success_dir):
            for fn in sorted([f for f in os.listdir(success_dir)
                               if Path(f).suffix.lower() == ".pdf"]):
                self._success_list.insert(tk.END, fn)

        if failed_dir and os.path.isdir(failed_dir):
            for fn in sorted([f for f in os.listdir(failed_dir)
                               if Path(f).suffix.lower() == ".pdf"]):
                self._failed_list.insert(tk.END, fn)

        self.preview_canvas.configure(
            text="Select a matched or failed PDF from the lists to preview",
            image="")

    def _on_preview_select(self, kind):
        if kind == "success":
            widget = self._success_list
            folder = self.success_folder.get()
        else:
            widget = self._failed_list
            folder = self.failed_folder.get()

        sel = widget.curselection()
        if not sel or not folder:
            return
        file_name = widget.get(sel[0])
        self._selected_preview_file = os.path.join(folder, file_name)
        self.preview_canvas.configure(
            text=f"Selected:\n{file_name}", image="")

    def preview_selected_pdf(self):
        if self._selected_preview_file \
                and os.path.isfile(self._selected_preview_file):
            self.show_pdf_preview(self._selected_preview_file)
        else:
            ToastNotification(
                self.root,
                "Select a PDF from the matched or failed list first", "warn")

    def show_pdf_preview(self, pdf_path):
        try:
            if POPPLER_PATH and os.path.isdir(POPPLER_PATH):
                img = convert_from_path(pdf_path, dpi=100,
                                        poppler_path=POPPLER_PATH)[0]
            else:
                img = convert_from_path(pdf_path, dpi=100)[0]
            img.thumbnail((440, 400), Image.Resampling.LANCZOS)
            self._preview_photo = ImageTk.PhotoImage(img)
            self.preview_canvas.configure(image=self._preview_photo, text="")
        except Exception as exc:
            self.preview_canvas.configure(
                text=f"Preview error:\n{exc}", image="")

    def open_output_folder(self):
        folder = None
        if self._selected_preview_file:
            folder = os.path.dirname(self._selected_preview_file)
        elif self.success_folder.get() and os.path.isdir(self.success_folder.get()):
            folder = self.success_folder.get()
        elif self.failed_folder.get() and os.path.isdir(self.failed_folder.get()):
            folder = self.failed_folder.get()
        else:
            folder = self.pdf_folder.get()

        if not folder or not os.path.isdir(folder):
            ToastNotification(self.root, "Select a valid folder first", "warn")
            return

        if platform.system() == "Windows":
            os.startfile(folder)
        elif platform.system() == "Darwin":
            os.system(f"open '{folder}'")
        else:
            os.system(f"xdg-open '{folder}'")

    def open_pdf_folder(self):
        folder = self.pdf_folder.get()
        if not folder or not os.path.isdir(folder):
            ToastNotification(self.root, "Select a PDF folder first", "warn")
            return
        if platform.system() == "Windows":
            os.startfile(folder)
        elif platform.system() == "Darwin":
            os.system(f"open '{folder}'")
        else:
            os.system(f"xdg-open '{folder}'")

    # ── Search ───────────────────────────────────────────────────
    def search_records(self):
        query = self.search_var.get().strip().lower()
        sr = self.search_results
        sr.configure(state="normal")
        sr.delete("1.0", tk.END)

        if not query:
            sr.insert(tk.END, "Enter text to search …", "muted")
            sr.configure(state="disabled")
            return
        if not self.excel_path.get() or not os.path.isfile(self.excel_path.get()):
            ToastNotification(self.root, "Select an Excel file first", "warn")
            sr.configure(state="disabled")
            return

        try:
            db = ExcelDatabase(self.excel_path.get())
            matches = [
                row for _, row in db.df.iterrows()
                if query in " ".join(
                    str(row.get(c, ""))
                    for c in ["Code", "Student Name", "Aadhaar Number"]
                ).lower()
            ]
            if not matches:
                sr.insert(tk.END, "No matching records found.", "muted")
            else:
                sr.insert(tk.END, f"Found {len(matches)} record(s)\n\n", "header")
                for row in matches[:50]:
                    status = str(row.get("Match Status", ""))
                    stag   = ("ok"   if "Matched" in status else
                              "fail" if "Failed"  in status else "muted")
                    sr.insert(tk.END, f"  {row['Code']}", "header")
                    sr.insert(tk.END, f"  │  {row['Student Name']}\n", "muted")
                    sr.insert(tk.END,
                              f"  Aadhaar: {row['Aadhaar Number']}  │  ", "muted")
                    sr.insert(tk.END, f"Status: {status or '—'}\n", stag)
                    if row.get("Failure Reason"):
                        sr.insert(tk.END,
                                  f"  Reason:  {row['Failure Reason']}\n", "fail")
                    if row.get("Scan Remark"):
                        sr.insert(tk.END,
                                  f"  Remark:  {row['Scan Remark']}\n", "warn")
                    sr.insert(tk.END, "  " + "─"*54 + "\n", "sep")
        except Exception as exc:
            ToastNotification(self.root, f"Search error: {exc}", "error")

        sr.configure(state="disabled")

    # ── Drag-and-drop ────────────────────────────────────────────
    def on_drop(self, event):
        data = (event.data.strip("{}")
                         .replace("{", "")
                         .replace("}", "")
                         .split()[0].strip())
        if os.path.isdir(data):
            self.pdf_folder.set(data)
        elif os.path.isfile(data):
            ext = Path(data).suffix.lower()
            if ext in [".xlsx", ".xls"]:
                self.excel_path.set(data)
            elif ext == ".pdf":
                self.pdf_folder.set(os.path.dirname(data))


# ─────────────────────────────────────────
# Entry point
# ─────────────────────────────────────────
def main():
    if dnd_available:
        root = TkinterDnD.Tk()
    else:
        root = tk.Tk()

    style = ttk.Style(root)
    try:
        style.theme_use("clam")
    except Exception:
        pass
    style.configure(
        "Vertical.TScrollbar",
        background=C["panel"],   troughcolor=C["surface"],
        arrowcolor=C["text_sec"], bordercolor=C["surface"],
        lightcolor=C["panel"],    darkcolor=C["panel"],
    )

    app = DocVerifyApp(root)
    root.mainloop()


if __name__ == "__main__":
    main()