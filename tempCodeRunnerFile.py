#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
DocVerify Pro – Enterprise Edition
Fully thread‑safe, fast, and robust enrollment verification.
"""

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
import time
import concurrent.futures
from pathlib import Path
from datetime import datetime as dt
from typing import Dict, List, Optional, Any, Tuple
from tkinter import filedialog, messagebox
from tkinter import ttk
import tkinter as tk

# ─── External libraries ────────────────────────────────────────────
try:
    from tkinterdnd2 import DND_FILES, TkinterDnD
    dnd_available = True
except ImportError:
    dnd_available = False

import pandas as pd
import pdfplumber
import pytesseract
from pdf2image import convert_from_path
from PIL import Image, ImageTk

# CustomTkinter (optional, but recommended)
try:
    import customtkinter as ctk
    CTK_AVAILABLE = True
except ImportError:
    CTK_AVAILABLE = False
    ctk = None

try:
    from rapidfuzz import fuzz
    def fuzzy_ratio(a: str, b: str) -> int:
        return int(fuzz.partial_ratio(a, b))
except ImportError:
    from difflib import SequenceMatcher
    def fuzzy_ratio(a: str, b: str) -> int:
        return int(SequenceMatcher(None, a, b).ratio() * 100)

# ─────────────────────────────────────────────────────────────────────
# SETTINGS (adjust as needed)
# ─────────────────────────────────────────────────────────────────────
APP_VERSION = "3.2.0"
APP_NAME    = "DocVerify Pro"
APP_TAGLINE = "Enterprise Enrollment Verification"

TESSERACT_CMD = r"C:\Program Files\Tesseract-OCR\tesseract.exe"
POPPLER_PATH  = r"C:\poppler\Library\bin"
pytesseract.pytesseract.tesseract_cmd = TESSERACT_CMD

SUPPORTED_PDF_EXTENSIONS = [".pdf"]
DEFAULT_NAME_MATCH_THRESHOLD = 90
SURNAME_THRESHOLD = 100          # exact match
FIRST_NAME_THRESHOLD = 90
MIDDLE_NAME_THRESHOLD = 90
EXTRACTION_TIMEOUT = 60          # seconds

# Strip common titles and suffixes (case‑insensitive)
TITLE_PREFIXES = re.compile(r"^(mr|ms|mrs|dr|prof|sir|mister)\.?\s+", re.IGNORECASE)
SUFFIXES = re.compile(r"\s+(jr|sr|ii|iii|iv|v|phd|md|esq)\.?$", re.IGNORECASE)

# ─────────────────────────────────────────────────────────────────────
# DESIGN TOKENS (CustomTkinter compatible)
# ─────────────────────────────────────────────────────────────────────
COLORS = {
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

# ─────────────────────────────────────────────────────────────────────
# UTILITY FUNCTIONS (enhanced)
# ─────────────────────────────────────────────────────────────────────
def ensure_folder(path: str) -> None:
    os.makedirs(path, exist_ok=True)

def file_hash(path: str, chunk_size: int = 8192) -> str:
    sha = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(chunk_size), b""):
            sha.update(chunk)
    return sha.hexdigest()

def quick_hash(path: str) -> Tuple[int, float]:
    """Return (file_size, modification_time) for quick duplicate check."""
    stat = os.stat(path)
    return stat.st_size, stat.st_mtime

def normalize_text(value) -> str:
    if value is None:
        return ""
    text = re.sub(r"\s+", " ", str(value).strip())
    return text.lower()

def clean_name(raw: str) -> str:
    if not raw:
        return ""
    clean = TITLE_PREFIXES.sub("", raw)
    clean = SUFFIXES.sub("", clean)
    clean = re.sub(r"[^a-zA-Z\s]", " ", clean)
    clean = re.sub(r"\s+", " ", clean).strip()
    return clean

def normalize_name_tokens(value) -> list:
    text = normalize_text(value)
    tokens = re.split(r"[^a-z0-9']+", text)
    return [t for t in tokens if t]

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

def course_names_match(expected: str, extracted: str, threshold: int = 70) -> bool:
    exp = normalize_text(expected)
    ext = normalize_text(extracted)
    if not exp or not ext:
        return False
    try:
        from rapidfuzz import fuzz as _fuzz
        score = int(_fuzz.token_set_ratio(exp, ext))
    except ImportError:
        tokens_exp = set(exp.split())
        tokens_ext = set(ext.split())
        shorter = tokens_exp if len(tokens_exp) <= len(tokens_ext) else tokens_ext
        longer = tokens_ext if len(tokens_exp) <= len(tokens_ext) else tokens_exp
        overlap = len(shorter & longer)
        score = int(overlap / max(len(shorter), 1) * 100)
    return score >= threshold

# ─────────────────────────────────────────────────────────────────────
# NAME MATCHER (Optimised)
# ─────────────────────────────────────────────────────────────────────
class NameMatcher:
    def __init__(
        self,
        surname_threshold: int = SURNAME_THRESHOLD,
        first_threshold: int = FIRST_NAME_THRESHOLD,
        middle_threshold: int = MIDDLE_NAME_THRESHOLD,
        strip_titles: bool = True,
    ):
        self.surname_threshold = surname_threshold
        self.first_threshold = first_threshold
        self.middle_threshold = middle_threshold
        self.strip_titles = strip_titles

    def parse_expected(self, name: str) -> Dict[str, Any]:
        if self.strip_titles:
            clean = clean_name(name)
        else:
            clean = name
        tokens = normalize_name_tokens(clean)
        if not tokens:
            return {"first": "", "middle": "", "last": "", "tokens": [], "count": 0}
        first = tokens[0]
        last = tokens[-1]
        middle = " ".join(tokens[1:-1]) if len(tokens) > 2 else ""
        return {
            "first": first,
            "middle": middle,
            "last": last,
            "tokens": tokens,
            "count": len(tokens),
        }

    def compare(self, expected: str, extracted: str) -> Dict[str, Any]:
        exp = self.parse_expected(expected)
        if self.strip_titles:
            clean_ext = clean_name(extracted)
        else:
            clean_ext = extracted
        ext_tokens = normalize_name_tokens(clean_ext)

        # Token count must match
        if exp["count"] != len(ext_tokens):
            return {
                "is_match": False,
                "reasons": ["Token Count Mismatch"],
                "scores": {"first": 0, "middle": 0, "surname": 0, "overall": 0},
                "parsed_expected": exp,
                "parsed_extracted": {"tokens": ext_tokens, "count": len(ext_tokens)},
                "debug": {"expected_tokens": exp["tokens"], "extracted_tokens": ext_tokens},
            }

        # ---- Optimise permutations ----
        # If more than 4 tokens, use token_set_ratio (order‑insensitive) for speed
        if len(ext_tokens) > 4:
            from rapidfuzz import fuzz as _fuzz
            exp_str = " ".join(exp["tokens"])
            ext_str = " ".join(ext_tokens)
            score_first = _fuzz.ratio(exp["first"], ext_tokens[0])
            score_surname = _fuzz.ratio(exp["last"], ext_tokens[-1])
            # For middle, compare the whole middle string
            exp_middle = " ".join(exp["tokens"][1:-1]) if exp["count"] > 2 else ""
            ext_middle = " ".join(ext_tokens[1:-1]) if len(ext_tokens) > 2 else ""
            if exp_middle and ext_middle:
                score_middle = _fuzz.ratio(exp_middle, ext_middle)
            else:
                score_middle = 100
            overall = min(score_first, score_middle, score_surname)
            best_scores = {
                "first": score_first,
                "middle": score_middle,
                "surname": score_surname,
                "overall": overall,
            }
        else:
            # Try all permutations for small names (≤4 tokens)
            best_score = -1
            best_scores = {}
            perms = list(itertools.permutations(ext_tokens)) if ext_tokens else [()]

            for perm in perms:
                if exp["count"] == 1:
                    score_first = fuzzy_ratio(exp["first"], perm[0]) if perm else 0
                    score_middle = 100
                    score_surname = 100
                    overall = score_first
                elif exp["count"] == 2:
                    score_first = fuzzy_ratio(exp["first"], perm[0]) if len(perm) > 0 else 0
                    score_surname = fuzzy_ratio(exp["last"], perm[1]) if len(perm) > 1 else 0
                    score_middle = 100
                    overall = min(score_first, score_surname)
                else:
                    exp_middle_tokens = exp["tokens"][1:-1] if exp["count"] > 2 else []
                    ext_middle_tokens = perm[1:-1] if len(perm) > 2 else []
                    exp_middle_str = " ".join(exp_middle_tokens) if exp_middle_tokens else ""
                    ext_middle_str = " ".join(ext_middle_tokens) if ext_middle_tokens else ""
                    score_first = fuzzy_ratio(exp["first"], perm[0]) if perm else 0
                    score_surname = fuzzy_ratio(exp["last"], perm[-1]) if len(perm) > 1 else 0
                    score_middle = fuzzy_ratio(exp_middle_str, ext_middle_str) if exp_middle_str and ext_middle_str else 100
                    overall = min(score_first, score_middle, score_surname)

                if overall > best_score:
                    best_score = overall
                    best_scores = {
                        "first": score_first,
                        "middle": score_middle,
                        "surname": score_surname,
                        "overall": overall,
                    }

        # Check thresholds
        reasons = []
        scores = best_scores
        if scores["surname"] < self.surname_threshold:
            reasons.append("Surname Mismatch")
        if scores["first"] < self.first_threshold:
            reasons.append("First Name Mismatch")
        if exp["count"] > 2 and scores["middle"] < self.middle_threshold:
            reasons.append("Middle Name Mismatch")

        is_match = (len(reasons) == 0)
        return {
            "is_match": is_match,
            "reasons": reasons,
            "scores": scores,
            "parsed_expected": exp,
            "parsed_extracted": {"tokens": ext_tokens, "count": len(ext_tokens)},
            "debug": {
                "expected_tokens": exp["tokens"],
                "extracted_tokens": ext_tokens,
            }
        }

# ─────────────────────────────────────────────────────────────────────
# PDF EXTRACTOR (with timeout and memory cleanup)
# ─────────────────────────────────────────────────────────────────────
class PDFExtractor:
    def __init__(self, poppler_path=None):
        self.poppler_path = poppler_path or POPPLER_PATH

    def extract_text(self, pdf_path):
        raw = ""
        scan_issue = ""
        try:
            with pdfplumber.open(pdf_path) as doc:
                for page in doc.pages:
                    raw += (page.extract_text() or "") + "\n"
        except Exception as exc:
            scan_issue = f"Text extraction failed: {exc}"
            raw = ""
        if len(raw.strip()) < 20:
            ocr_text = self.ocr_pdf(pdf_path)
            if ocr_text.strip():
                scan_issue = scan_issue or "OCR fallback used"
            else:
                scan_issue = scan_issue or "Unable to extract usable text from PDF"
            raw = ocr_text
        return raw, scan_issue

    def ocr_pdf(self, pdf_path):
        out = ""
        try:
            if self.poppler_path and os.path.isdir(self.poppler_path):
                images = convert_from_path(pdf_path, dpi=150, poppler_path=self.poppler_path)
            else:
                images = convert_from_path(pdf_path, dpi=150)
        except Exception:
            return out
        for img in images:
            out += pytesseract.image_to_string(img, lang="eng", config="--oem 3 --psm 6") + "\n"
        # Free memory
        del images
        return out

    def extract_fields(self, text):
        data = {
            "code": "",
            "name": "",
            "aadhaar": "",
            "start_date": "",
            "end_date": "",
            "course_name": "",
        }
        text = text.replace("\r", "\n")

        # Enrollment code
        m = re.search(r"\bDMCFSJU\d+\b", text, re.IGNORECASE)
        if m:
            data["code"] = m.group(0).strip()

        # Aadhaar
        m = re.search(r"\b[2-9]\d{3}\s?\d{4}\s?\d{4}\b", text)
        if m:
            data["aadhaar"] = normalize_aadhaar(m.group(0))

        # Dates
        def extract_labeled_date(labels):
            for lp in labels:
                m2 = re.search(lp, text, re.IGNORECASE)
                if m2:
                    cand = m2.group(1).strip()
                    cand = re.split(r"[\n\r]|Course|Aadhaar|DOB|Start|End", cand)[0].strip()
                    p = parse_date(cand)
                    if p:
                        return p
            return None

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
            data["end_date"] = ed.strftime("%Y-%m-%d")

        if not (sd and ed):
            dates = [parse_date(x) for x in re.findall(r"\b\d{1,2}[/-]\d{1,2}[/-]\d{2,4}\b", text)]
            dates = [d for d in dates if d]
            if len(dates) >= 2:
                if not data["start_date"]:
                    data["start_date"] = dates[0].strftime("%Y-%m-%d")
                if not data["end_date"]:
                    data["end_date"] = dates[1].strftime("%Y-%m-%d")

        # Student name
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
                cand = re.split(r"[\n\r]|Course|Aadhaar|DOB", m3.group(1).strip())[0].strip().lstrip(":").strip()
                if len(cand) > 2:
                    data["name"] = cand
                    break
        if not data["name"]:
            for line in [ln.strip() for ln in text.splitlines() if ln.strip()]:
                if ("name" not in line.lower()
                        and len(line.split()) >= 2
                        and len(line) <= 45
                        and any(c.isalpha() for c in line)):
                    data["name"] = line
                    break

        # Course name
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
        m4 = None
        for pat in course_patterns:
            m4 = re.search(pat, text, re.IGNORECASE)
            if m4:
                break
        if m4:
            raw_course = m4.group(1).strip()
            raw_course = re.sub(r"[\r\n]+", " ", raw_course)
            raw_course = course_stop.split(raw_course)[0].strip()
            raw_course = re.sub(r"^(Name|Title)\s*[:\-]\s*", "", raw_course, flags=re.IGNORECASE).strip()
            raw_course = re.sub(r"\s{2,}", " ", raw_course)
            if len(raw_course) > 2:
                data["course_name"] = raw_course

        return data

# ─────────────────────────────────────────────────────────────────────
# EXCEL DATABASE (with component scores)
# ─────────────────────────────────────────────────────────────────────
class ExcelDatabase:
    REQUIRED_COLUMNS = ["Code", "Student Name", "Aadhaar Number",
                        "Course Start Date", "Course End Date"]
    OPTIONAL_COLUMNS = ["Course Name", "Course Title", "Program Name"]

    def __init__(self, path: str):
        self.path = path
        self.df = pd.DataFrame()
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
        new_cols = [
            "Extracted_Name", "Extracted_Aadhaar", "Extracted_Start_Date",
            "Extracted_End_Date", "Extracted_Course_Name", "Match Status",
            "Failure Reason", "Processed Time", "Scan Remark", "Remark", "Source PDF",
            "First_Name_Score", "Middle_Name_Score", "Surname_Score",
            "Overall_Score", "Name_Components_Status"
        ]
        for col in new_cols:
            if col not in self.df.columns:
                self.df[col] = ""

    def get_lookup(self):
        return {normalize_code(row["Code"]): idx for idx, row in self.df.iterrows()}

    def append_failed_record(self, extracted, status, reason, source_file="", name_scores=None):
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
            "First_Name_Score":      name_scores.get("first", 0) if name_scores else 0,
            "Middle_Name_Score":     name_scores.get("middle", 0) if name_scores else 0,
            "Surname_Score":         name_scores.get("surname", 0) if name_scores else 0,
            "Overall_Score":         name_scores.get("overall", 0) if name_scores else 0,
            "Name_Components_Status": "; ".join([r for r in reason.split("; ") if "Name" in r or "Token" in r])
        }
        for col in self.df.columns:
            if col not in row:
                row[col] = ""
        self.df = pd.concat([self.df, pd.DataFrame([row])], ignore_index=True)

    def update_row(self, idx, extracted, status, reason, name_scores=None):
        self.df.at[idx, "Extracted_Name"] = extracted.get("name", "")
        self.df.at[idx, "Extracted_Aadhaar"] = extracted.get("aadhaar", "")
        self.df.at[idx, "Extracted_Start_Date"] = extracted.get("start_date", "")
        self.df.at[idx, "Extracted_End_Date"] = extracted.get("end_date", "")
        self.df.at[idx, "Extracted_Course_Name"] = extracted.get("course_name", "")
        self.df.at[idx, "Match Status"] = status
        self.df.at[idx, "Failure Reason"] = reason
        self.df.at[idx, "Scan Remark"] = extracted.get("scan_issue", "")
        self.df.at[idx, "Remark"] = reason
        self.df.at[idx, "Processed Time"] = dt.now().strftime("%Y-%m-%d %H:%M:%S")
        if name_scores:
            self.df.at[idx, "First_Name_Score"] = name_scores.get("first", 0)
            self.df.at[idx, "Middle_Name_Score"] = name_scores.get("middle", 0)
            self.df.at[idx, "Surname_Score"] = name_scores.get("surname", 0)
            self.df.at[idx, "Overall_Score"] = name_scores.get("overall", 0)
            self.df.at[idx, "Name_Components_Status"] = "; ".join([r for r in reason.split("; ") if "Name" in r or "Token" in r])

    def save_report(self, output_folder):
        ensure_folder(output_folder)
        ts = dt.now().strftime("%Y%m%d_%H%M%S")
        path = os.path.join(output_folder, f"VERIFICATION_REPORT_{ts}.xlsx")
        self.df.to_excel(path, index=False)
        return path

    def export_failed(self, output_folder):
        ensure_folder(output_folder)
        rows = self.df[self.df["Match Status"].str.contains("Failed", na=False)]
        if rows.empty:
            return None
        ts = dt.now().strftime("%Y%m%d_%H%M%S")
        path = os.path.join(output_folder, f"FAILED_REPORT_{ts}.xlsx")
        rows.to_excel(path, index=False)
        return path

# ─────────────────────────────────────────────────────────────────────
# VERIFIER (uses NameMatcher)
# ─────────────────────────────────────────────────────────────────────
class PDFVerifier:
    def __init__(self, excel_db: ExcelDatabase):
        self.excel_db = excel_db
        self.lookup = excel_db.get_lookup()
        self.name_matcher = NameMatcher(
            surname_threshold=SURNAME_THRESHOLD,
            first_threshold=FIRST_NAME_THRESHOLD,
            middle_threshold=MIDDLE_NAME_THRESHOLD,
            strip_titles=True,
        )

    def verify(self, extracted_data: dict):
        code = normalize_code(extracted_data.get("code", ""))
        aadhaar = normalize_aadhaar(extracted_data.get("aadhaar", ""))
        s_date = extracted_data.get("start_date", "")
        e_date = extracted_data.get("end_date", "")
        name = extracted_data.get("name", "")
        scan_issue = extracted_data.get("scan_issue", "")

        reasons = []
        if scan_issue:
            reasons.append("Document not clear")

        if not code:
            if scan_issue:
                return None, "Failed", ["Document not found", "Document not clear"], {}
            return None, "Failed", ["Document not found"], {}

        if code not in self.lookup:
            return None, "Failed", ["Enrollment code not found in Excel"], {}

        idx = self.lookup[code]
        row = self.excel_db.df.loc[idx]

        if str(row.get("Match Status", "")).strip().lower() == "matched":
            return idx, "Matched", ["Already matched"], {}

        ex_name = row.get("Student Name", "")
        ex_aadhaar = normalize_aadhaar(row.get("Aadhaar Number", ""))
        ex_course = row.get(self.excel_db.course_column, "")
        ex_sd = parse_date(row.get("Course Start Date", ""))
        ex_ed = parse_date(row.get("Course End Date", ""))

        ext_sd = parse_date(s_date)
        ext_ed = parse_date(e_date)

        # Name comparison
        name_result = self.name_matcher.compare(ex_name, name)
        name_scores = name_result["scores"]
        if not name_result["is_match"]:
            reasons.extend(name_result["reasons"])

        # Aadhaar
        if aadhaar and ex_aadhaar and aadhaar != ex_aadhaar:
            reasons.append("Aadhaar mismatch")
        elif not aadhaar and ex_aadhaar:
            reasons.append("Aadhaar missing or unclear")

        # Dates
        if ex_sd and not ext_sd:
            reasons.append("Start date missing or unclear")
        elif ex_sd and ext_sd and ext_sd != ex_sd:
            reasons.append("Course start date mismatch")
        if ex_ed and not ext_ed:
            reasons.append("End date missing or unclear")
        elif ex_ed and ext_ed and ext_ed != ex_ed:
            reasons.append("Course end date mismatch")

        # Course
        if ex_course and extracted_data.get("course_name"):
            if not course_names_match(ex_course, extracted_data["course_name"]):
                reasons.append("Course name mismatch")
        elif ex_course and not extracted_data.get("course_name"):
            reasons.append("Course name missing or unclear")

        status = "Matched" if not reasons else "Failed"
        reason_str = "; ".join(reasons)
        return idx, status, reason_str, name_scores

# ─────────────────────────────────────────────────────────────────────
# PROCESSING ENGINE (thread‑safe, with per‑file error handling and timeout)
# ─────────────────────────────────────────────────────────────────────
class ProcessingEngine(threading.Thread):
    def __init__(self, app, excel_path, pdf_folder, success_folder, failed_folder):
        super().__init__(daemon=True)
        self.app = app
        self.root = app.root
        self.excel_path = os.path.abspath(excel_path)
        self.pdf_folder = os.path.abspath(pdf_folder)
        self.success_folder = os.path.abspath(success_folder)
        self.failed_folder = os.path.abspath(failed_folder)
        self.log_queue = app.log_queue
        self.progress_queue = app.progress_queue
        self.stop_event = threading.Event()
        logging.basicConfig(filename="processing.log", level=logging.INFO,
                            format="%(asctime)s - %(levelname)s - %(message)s")
        # Rotate log if > 5 MB
        if os.path.exists("processing.log") and os.path.getsize("processing.log") > 5 * 1024 * 1024:
            os.rename("processing.log", f"processing_{dt.now().strftime('%Y%m%d_%H%M%S')}.log")

    def run(self):
        try:
            self.process()
        except Exception as exc:
            self.log(f"Critical error: {exc}")
            logging.error(f"Critical error: {exc}")
            self.root.after(0, self.app.set_running, False)

    def process(self):
        self.log("Initialising verification engine …")
        try:
            excel_db = ExcelDatabase(self.excel_path)
        except Exception as e:
            self.log(f"Failed to load Excel: {e}")
            self.root.after(0, self.app.set_running, False)
            return

        extractor = PDFExtractor(poppler_path=POPPLER_PATH)
        verifier = PDFVerifier(excel_db)

        files = sorted([f for f in os.listdir(self.pdf_folder)
                        if Path(f).suffix.lower() in SUPPORTED_PDF_EXTENSIONS])
        total = len(files)
        processed = success = failed = 0
        seen_hashes = set()

        if total == 0:
            self.log("⚠  No PDF files found in the selected folder.")
            self.root.after(0, self.app.set_running, False)
            return

        self.log(f"Found {total} PDF file(s). Starting batch …")

        for file_name in files:
            if self.stop_event.is_set():
                break

            pdf_path = os.path.join(self.pdf_folder, file_name)
            processed += 1
            self.progress_queue.put((processed, total, success, failed))
            self.log(f"→  Processing [{processed}/{total}]: {file_name}")

            # Quick duplicate check (size + mtime)
            try:
                size, mtime = quick_hash(pdf_path)
                file_key = (size, mtime)
                if file_key in seen_hashes:
                    self.log("   ✗  Duplicate detected (size/mtime) — skipping")
                    failed += 1
                    dup_folder = os.path.join(os.path.dirname(self.failed_folder), "DUPLICATES")
                    self.move_file(pdf_path, dup_folder, f"DUPLICATE_{file_name}")
                    continue
                seen_hashes.add(file_key)
            except Exception as e:
                self.log(f"   ⚠  Quick hash error: {e}")

            # Per‑file exception handling and timeout
            try:
                with concurrent.futures.ThreadPoolExecutor(max_workers=1) as executor:
                    future = executor.submit(self._process_single_file, pdf_path, file_name, extractor, verifier, excel_db)
                    result = future.result(timeout=EXTRACTION_TIMEOUT)
                    if result is None:
                        # Timeout or error
                        failed += 1
                        self.move_file(pdf_path, self.failed_folder, f"TIMEOUT_{file_name}")
                        continue
                    row_idx, status, reason, name_scores = result
            except concurrent.futures.TimeoutError:
                self.log(f"   ✗  Timeout (> {EXTRACTION_TIMEOUT}s) — moving to failed")
                failed += 1
                self.move_file(pdf_path, self.failed_folder, f"TIMEOUT_{file_name}")
                continue
            except Exception as e:
                self.log(f"   ✗  Unexpected error: {e} — moving to failed")
                failed += 1
                self.move_file(pdf_path, self.failed_folder, f"ERROR_{file_name}")
                continue

            if status == "Matched" and reason == "Already matched":
                self.log("   ⚠  Record already matched in Excel — skipping")
                continue

            if status == "Failed":
                self.log(f"   ✗  Failed: {reason}")
                failed += 1
                self.move_file(pdf_path, self.failed_folder, f"FAILED_{file_name}")
                if row_idx is not None:
                    excel_db.update_row(row_idx, extracted, status, reason, name_scores)
                else:
                    excel_db.append_failed_record(extracted, status, reason, source_file=file_name, name_scores=name_scores)
                continue

            # Success
            self.log("   ✓  Matched successfully")
            success += 1
            row = excel_db.df.loc[row_idx]
            norm_name = normalize_text(row.get("Student Name", "")).replace(" ", "_")[:32]
            new_name = self.safe_filename(f"{extracted.get('code')}_{norm_name}.pdf")
            self.move_file(pdf_path, self.success_folder, new_name)
            excel_db.update_row(row_idx, extracted, "Matched", "", name_scores)

        # Reports
        rpt = excel_db.save_report(os.path.dirname(self.excel_path))
        frpt = excel_db.export_failed(os.path.dirname(self.excel_path))
        self.log(f"Report saved → {rpt}")
        if frpt:
            self.log(f"Failed report → {frpt}")
        self.log("━━  Processing complete  ━━")
        self.root.after(0, self.app.set_counts, processed, success, failed)
        self.root.after(0, self.app.set_running, False)
        self.root.after(0, self.app.notify_completion, processed, success, failed)

    def _process_single_file(self, pdf_path, file_name, extractor, verifier, excel_db):
        """Process a single PDF and return (row_idx, status, reason, name_scores)."""
        raw, scan_issue = extractor.extract_text(pdf_path)
        extracted = extractor.extract_fields(raw)
        extracted["scan_issue"] = scan_issue

        self.log(f"   Extracted: code={extracted.get('code')}, "
                 f"name={extracted.get('name', '')[:28]}, "
                 f"course={extracted.get('course_name', '')[:30]}")
        if scan_issue:
            self.log(f"   ⚠  Scan remark: {scan_issue}")

        if not extracted.get("code"):
            self.log("   ✗  Enrollment code missing — moved to failed")
            return None, "Failed", ["Enrollment code missing"], {}

        row_idx, status, reason, name_scores = verifier.verify(extracted)
        return row_idx, status, reason, name_scores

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
            shutil.move(src, dest)  # Use move instead of copy
            self.log(f"   Moved → {dest}")
        except Exception as exc:
            self.log(f"   Move error: {exc}")

    def log(self, msg):
        self.log_queue.put(msg)

# ─────────────────────────────────────────────────────────────────────
# PREMIUM UI – Full CustomTkinter (with fallback)
# ─────────────────────────────────────────────────────────────────────

def hex_to_rgb(h):
    h = h.lstrip("#")
    return tuple(int(h[i:i+2], 16) for i in (0, 2, 4))

class AnimatedCounter:
    def __init__(self, label_widget, duration_ms=600, steps=20):
        self.label = label_widget
        self.duration = duration_ms
        self.steps = steps
        self._current = 0
        self._target = 0
        self._job = None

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
        nxt = int(start + step)
        self._current = nxt
        self.label.configure(text=str(nxt))
        delay = self.duration // self.steps
        self._job = self.label.after(delay, lambda: self._animate(nxt, end, remaining-1))

class PulsingDot(tk.Canvas):
    def __init__(self, parent, color=COLORS["success"], size=10, **kw):
        super().__init__(parent, width=size, height=size,
                         bg=parent.cget("bg"), highlightthickness=0, **kw)
        self.color = color
        self.size = size
        self._phase = 0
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

class ModernCard(tk.Frame):
    def __init__(self, parent, title="", icon="", **kw):
        super().__init__(parent, bg=COLORS["card"], **kw)
        if title:
            hdr = tk.Frame(self, bg=COLORS["card"])
            hdr.pack(fill="x", padx=PAD, pady=(PAD, 6))
            if icon:
                tk.Label(hdr, text=icon, bg=COLORS["card"], fg=COLORS["accent"],
                         font=("Segoe UI Emoji", 11)).pack(side="left", padx=(0, 6))
            tk.Label(hdr, text=title, bg=COLORS["card"], fg=COLORS["text"],
                     font=FONT_BOLD).pack(side="left")
            tk.Frame(self, bg=COLORS["border_subtle"], height=1).pack(
                fill="x", padx=PAD, pady=(0, 6))

class StatCard(tk.Frame):
    def __init__(self, parent, label, color, icon="", **kw):
        super().__init__(parent, bg=COLORS["card"], padx=PAD, pady=14, **kw)
        top = tk.Frame(self, bg=COLORS["card"])
        top.pack(fill="x")
        tk.Label(top, text=icon, bg=COLORS["card"], fg=color,
                 font=("Segoe UI Emoji", 16)).pack(side="left")
        tk.Label(top, text=label, bg=COLORS["card"], fg=COLORS["text_sec"],
                 font=("Segoe UI", 9)).pack(side="left", padx=(6, 0))
        self.value_lbl = tk.Label(self, text="0", bg=COLORS["card"], fg=color,
                                  font=("Segoe UI Light", 30))
        self.value_lbl.pack(anchor="w")
        self.counter = AnimatedCounter(self.value_lbl)

    def set_value(self, v):
        self.counter.set_value(v)

class PathSelector(tk.Frame):
    def __init__(self, parent, label, variable, browse_cmd,
                 browse_type="folder", drop_enabled=False, **kw):
        super().__init__(parent, bg=COLORS["card"], **kw)
        tk.Label(self, text=label, bg=COLORS["card"], fg=COLORS["text_sec"],
                 font=("Segoe UI", 9)).pack(anchor="w", padx=2, pady=(0, 3))
        row = tk.Frame(self, bg=COLORS["card"])
        row.pack(fill="x")
        entry = tk.Entry(row, textvariable=variable, bg=COLORS["surface"],
                         fg=COLORS["text"], insertbackground=COLORS["accent"],
                         relief="flat", font=FONT_BODY, bd=0)
        entry.pack(side="left", fill="x", expand=True, ipady=7, ipadx=8)
        btn = tk.Button(row, text="Browse", command=browse_cmd,
                        bg=COLORS["border"], fg=COLORS["text"], relief="flat",
                        font=("Segoe UI", 9), padx=12, cursor="hand2",
                        activebackground=COLORS["accent"], activeforeground=COLORS["text"])
        btn.pack(side="left", padx=(4, 0))
        if drop_enabled and dnd_available:
            try:
                entry.drop_target_register(DND_FILES)
                entry.dnd_bind("<<Drop>>", browse_cmd)
            except Exception:
                pass
        tk.Frame(self, bg=COLORS["border"], height=1).pack(fill="x", pady=(4, 0))

class TerminalConsole(tk.Frame):
    def __init__(self, parent, **kw):
        super().__init__(parent, bg=COLORS["surface"], **kw)
        hdr = tk.Frame(self, bg="#060b16", pady=6, padx=PAD)
        hdr.pack(fill="x")
        for d in [COLORS["error"], COLORS["warn"], COLORS["success"]]:
            tk.Canvas(hdr, width=9, height=9, bg="#060b16",
                      highlightthickness=0).pack(side="left", padx=2)
        tk.Label(hdr, text="Activity Log", bg="#060b16",
                 fg=COLORS["text_sec"], font=("Segoe UI", 9)).pack(side="left", padx=(10, 0))
        self.text = tk.Text(
            self, height=12, wrap="word",
            bg=COLORS["surface"], fg="#a8d5ff",
            insertbackground=COLORS["accent"],
            font=FONT_MONO, bd=0, relief="flat",
            selectbackground=COLORS["border"],
            state="disabled",
        )
        self.text.pack(fill="both", expand=True, padx=1, pady=1)
        sb = ttk.Scrollbar(self, orient="vertical", command=self.text.yview)
        sb.place(relx=1, rely=0, relheight=1, anchor="ne")
        self.text.configure(yscrollcommand=sb.set)
        self.text.tag_configure("ts", foreground=COLORS["text_muted"], font=FONT_MONO)
        self.text.tag_configure("ok", foreground=COLORS["success"])
        self.text.tag_configure("fail", foreground=COLORS["error"])
        self.text.tag_configure("warn", foreground=COLORS["warn"])
        self.text.tag_configure("info", foreground="#a8d5ff")
        self.text.tag_configure("section", foreground=COLORS["accent"],
                                font=("Consolas", 9, "bold"))

    def append(self, message):
        self.text.configure(state="normal")
        ts = dt.now().strftime("%H:%M:%S")
        self.text.insert(tk.END, f"[{ts}] ", "ts")
        tag = "info"
        if "✓" in message or "Matched" in message:
            tag = "ok"
        elif "✗" in message or "Failed" in message or "error" in message.lower():
            tag = "fail"
        elif "⚠" in message or "Warning" in message:
            tag = "warn"
        elif "━━" in message:
            tag = "section"
        self.text.insert(tk.END, message + "\n", tag)
        self.text.configure(state="disabled")
        self.text.see(tk.END)

    def clear(self):
        self.text.configure(state="normal")
        self.text.delete("1.0", tk.END)
        self.text.configure(state="disabled")

class SidebarItem(tk.Frame):
    def __init__(self, parent, label, icon, command, active=False, **kw):
        super().__init__(parent, bg=COLORS["sidebar_active"] if active else COLORS["sidebar"],
                         cursor="hand2", pady=0, **kw)
        self._active = active
        self._command = command
        accent_bar = tk.Frame(self, bg=COLORS["accent"] if active else COLORS["sidebar"], width=3)
        accent_bar.pack(side="left", fill="y")
        self._bar = accent_bar
        inner = tk.Frame(self, bg=self.cget("bg"), padx=12, pady=11)
        inner.pack(side="left", fill="x", expand=True)
        self._icon_lbl = tk.Label(inner, text=icon, bg=inner.cget("bg"),
                                  fg=COLORS["accent"] if active else COLORS["text_sec"],
                                  font=("Segoe UI Emoji", 13))
        self._icon_lbl.pack(side="left", padx=(0, 8))
        self._text_lbl = tk.Label(inner, text=label, bg=inner.cget("bg"),
                                  fg=COLORS["text"] if active else COLORS["text_sec"],
                                  font=FONT_BOLD if active else FONT_BODY)
        self._text_lbl.pack(side="left")
        for w in [self, inner, self._icon_lbl, self._text_lbl]:
            w.bind("<Button-1>", self._click)
            w.bind("<Enter>", self._hover_on)
            w.bind("<Leave>", self._hover_off)

    def _click(self, e):
        if self._command:
            self._command()

    def _hover_on(self, e):
        if not self._active:
            self.configure(bg=COLORS["sidebar_hover"])

    def _hover_off(self, e):
        if not self._active:
            self.configure(bg=COLORS["sidebar"])

    def set_active(self, val):
        self._active = val
        bg = COLORS["sidebar_active"] if val else COLORS["sidebar"]
        self.configure(bg=bg)
        self._bar.configure(bg=COLORS["accent"] if val else COLORS["sidebar"])

class ToastNotification:
    def __init__(self, parent, message, kind="info", duration=3500):
        colors = {"info": COLORS["accent"], "success": COLORS["success"],
                  "error": COLORS["error"], "warn": COLORS["warn"]}
        icons = {"info": "ℹ", "success": "✓", "error": "✗", "warn": "⚠"}
        color = colors.get(kind, COLORS["accent"])
        icon = icons.get(kind, "ℹ")
        self.win = tk.Toplevel(parent)
        self.win.overrideredirect(True)
        self.win.attributes("-topmost", True)
        sw = parent.winfo_screenwidth()
        w, h = 340, 56
        self.win.geometry(f"{w}x{h}+{sw-w-24}+{parent.winfo_screenheight()-180}")
        self.win.configure(bg=COLORS["card"])
        tk.Label(self.win, text=icon, bg=color, fg="white",
                 font=("Segoe UI", 14), width=2).pack(side="left", fill="y")
        tk.Label(self.win, text=message, bg=COLORS["card"], fg=COLORS["text"],
                 font=FONT_BODY, wraplength=260, justify="left").pack(side="left", padx=12)
        self.win.after(duration, self._fade)

    def _fade(self):
        try:
            self.win.destroy()
        except Exception:
            pass

class SplashScreen:
    def __init__(self, parent):
        self.win = tk.Toplevel(parent)
        self.win.overrideredirect(True)
        w, h = 480, 280
        sw = parent.winfo_screenwidth()
        sh = parent.winfo_screenheight()
        self.win.geometry(f"{w}x{h}+{(sw-w)//2}+{(sh-h)//2}")
        self.win.attributes("-topmost", True)
        self.win.configure(bg=COLORS["bg"])
        cv = tk.Canvas(self.win, width=w, height=h,
                       bg=COLORS["bg"], highlightthickness=0)
        cv.pack(fill="both", expand=True)
        for i in range(4):
            r, g, b = hex_to_rgb(COLORS["accent"])
            alpha = 1.0 - i*0.22
            c = "#{:02x}{:02x}{:02x}".format(int(r*alpha), int(g*alpha), int(b*alpha))
            cv.create_rectangle(0, i, w, i+1, fill=c, outline="")
        cv.create_text(w//2, 80, text="⬡", fill=COLORS["accent"],
                       font=("Segoe UI Emoji", 36), anchor="center")
        cv.create_text(w//2, 140, text=APP_NAME, fill=COLORS["text"],
                       font=("Segoe UI Light", 22), anchor="center")
        cv.create_text(w//2, 170, text=APP_TAGLINE, fill=COLORS["text_sec"],
                       font=("Segoe UI", 10), anchor="center")
        self.bar = cv.create_rectangle(40, 220, 40, 236,
                                       fill=COLORS["accent"], outline="")
        self.cv = cv
        self.w = w
        self._progress = 0
        self._animate()

    def _animate(self):
        if self._progress >= self.w - 80:
            self.win.destroy()
            return
        self._progress += 12
        self.cv.coords(self.bar, 40, 220, 40+self._progress, 236)
        self.win.after(20, self._animate)

# ─────────────────────────────────────────────────────────────────────
# MAIN APPLICATION (Enterprise UI)
# ─────────────────────────────────────────────────────────────────────
class DocVerifyApp:
    def __init__(self, root):
        self.root = root
        self.root.title(f"{APP_NAME} — {APP_TAGLINE}")
        self.root.geometry("1280x800")
        self.root.minsize(1080, 700)
        self.root.configure(bg=COLORS["bg"])

        if CTK_AVAILABLE:
            ctk.set_appearance_mode("dark")
            ctk.set_default_color_theme("blue")

        self.log_queue = queue.Queue()
        self.progress_queue = queue.Queue()
        self.process_thread = None
        self.is_running = False
        self._dark_mode = True

        self.excel_path = tk.StringVar()
        self.pdf_folder = tk.StringVar()
        self.success_folder = tk.StringVar()
        self.failed_folder = tk.StringVar()
        self.status_text = tk.StringVar(value="Ready")
        self.search_var = tk.StringVar()
        self._selected_preview_file = None

        self._stat_cards = {}

        self._build_layout()
        self._show_page("verify")
        self.root.after(200, self._poll_queues)
        SplashScreen(self.root)

    def _build_layout(self):
        self._build_topbar()
        body = tk.Frame(self.root, bg=COLORS["bg"])
        body.pack(fill="both", expand=True)
        self._build_sidebar(body)
        self.content = tk.Frame(body, bg=COLORS["bg"])
        self.content.pack(side="left", fill="both", expand=True, padx=PAD, pady=PAD)
        self.pages = {}
        self._build_verify_page()
        self._build_search_page()
        self._build_settings_page()

    def _build_topbar(self):
        bar = tk.Frame(self.root, bg=COLORS["sidebar"], height=52)
        bar.pack(fill="x", side="top")
        bar.pack_propagate(False)
        logo_frame = tk.Frame(bar, bg=COLORS["sidebar"], width=220)
        logo_frame.pack(side="left", fill="y")
        logo_frame.pack_propagate(False)
        tk.Label(logo_frame, text="⬡", bg=COLORS["sidebar"], fg=COLORS["accent"],
                 font=("Segoe UI Emoji", 18)).pack(side="left", padx=(16, 6), pady=14)
        tk.Label(logo_frame, text=APP_NAME, bg=COLORS["sidebar"], fg=COLORS["text"],
                 font=("Segoe UI Semibold", 12)).pack(side="left")
        right = tk.Frame(bar, bg=COLORS["sidebar"])
        right.pack(side="right", padx=16, fill="y")
        self._status_dot = PulsingDot(right, color=COLORS["text_muted"], size=10)
        self._status_dot.pack(side="left", pady=20, padx=(0, 6))
        self._status_lbl = tk.Label(right, textvariable=self.status_text,
                                    bg=COLORS["sidebar"], fg=COLORS["text_sec"],
                                    font=("Segoe UI", 9))
        self._status_lbl.pack(side="left", pady=20)
        tk.Label(right, text=f"v{APP_VERSION}", bg=COLORS["sidebar"],
                 fg=COLORS["text_muted"], font=("Segoe UI", 8)).pack(side="left", padx=(16, 0))
        tk.Frame(self.root, bg=COLORS["border_subtle"], height=1).pack(fill="x")

    def _build_sidebar(self, parent):
        sidebar = tk.Frame(parent, bg=COLORS["sidebar"], width=220)
        sidebar.pack(side="left", fill="y")
        sidebar.pack_propagate(False)
        tk.Frame(sidebar, bg=COLORS["border_subtle"], height=1).pack(fill="x", pady=(8, 0))
        self._sidebar_items = {}
        nav_items = [
            ("verify", "Verification", "📋"),
            ("search", "Search Records", "🔍"),
            ("settings", "Settings", "⚙"),
        ]
        for key, label, icon in nav_items:
            item = SidebarItem(sidebar, label, icon,
                               command=lambda k=key: self._show_page(k))
            item.pack(fill="x")
            self._sidebar_items[key] = item
        footer = tk.Frame(sidebar, bg=COLORS["sidebar"])
        footer.pack(side="bottom", fill="x", pady=12, padx=PAD)
        tk.Frame(footer, bg=COLORS["border_subtle"], height=1).pack(fill="x", pady=(0, 8))
        tk.Label(footer, text=APP_TAGLINE, bg=COLORS["sidebar"],
                 fg=COLORS["text_muted"], font=("Segoe UI", 8),
                 wraplength=180, justify="left").pack(anchor="w")

    def _show_page(self, key):
        for k, frame in self.pages.items():
            frame.pack_forget()
        if key in self.pages:
            self.pages[key].pack(fill="both", expand=True)
        for k, item in self._sidebar_items.items():
            item.set_active(k == key)

    def _build_verify_page(self):
        page = tk.Frame(self.content, bg=COLORS["bg"])
        self.pages["verify"] = page
        th = tk.Frame(page, bg=COLORS["bg"])
        th.pack(fill="x", pady=(0, PAD))
        tk.Label(th, text="Verification Dashboard", bg=COLORS["bg"],
                 fg=COLORS["text"], font=FONT_HERO).pack(side="left")
        tk.Label(th, text="AI-powered batch PDF matching", bg=COLORS["bg"],
                 fg=COLORS["text_sec"], font=FONT_BODY).pack(side="left", padx=(12, 0), anchor="s", pady=(0, 5))
        stats_row = tk.Frame(page, bg=COLORS["bg"])
        stats_row.pack(fill="x", pady=(0, PAD))
        stat_defs = [
            ("processed", "Processed", COLORS["cyan"], "📁"),
            ("success", "Matched", COLORS["success"], "✓"),
            ("failed", "Failed", COLORS["error"], "✗"),
            ("remaining", "Remaining", COLORS["warn"], "⏳"),
        ]
        for key, lbl, color, icon in stat_defs:
            card = StatCard(stats_row, lbl, color, icon)
            card.pack(side="left", fill="x", expand=True, padx=(0, 8))
            self._stat_cards[key] = card
        cols = tk.Frame(page, bg=COLORS["bg"])
        cols.pack(fill="both", expand=True)
        cols.columnconfigure(0, weight=3)
        cols.columnconfigure(1, weight=2)
        left = tk.Frame(cols, bg=COLORS["bg"])
        left.grid(row=0, column=0, sticky="nsew", padx=(0, PAD))
        self._build_file_config(left)
        self._build_progress_section(left)
        self._build_console_section(left)
        right = tk.Frame(cols, bg=COLORS["bg"])
        right.grid(row=0, column=1, sticky="nsew")
        self._build_preview_section(right)

    def _build_file_config(self, parent):
        card = ModernCard(parent, "Configuration", "⚙")
        card.pack(fill="x", pady=(0, PAD))
        body = tk.Frame(card, bg=COLORS["card"])
        body.pack(fill="x", padx=PAD, pady=(0, PAD))
        rows = [
            ("Excel Database", self.excel_path, self.browse_excel, "file"),
            ("PDF Source", self.pdf_folder, self.browse_pdf, "folder"),
            ("Success Output", self.success_folder, self.browse_success, "folder"),
            ("Failed Output", self.failed_folder, self.browse_failed, "folder"),
        ]
        for label, var, cmd, kind in rows:
            PathSelector(body, label, var, cmd, browse_type=kind).pack(fill="x", pady=(0, 10))
        btn_row = tk.Frame(card, bg=COLORS["card"])
        btn_row.pack(fill="x", padx=PAD, pady=(0, PAD))
        if CTK_AVAILABLE:
            self._start_btn = ctk.CTkButton(btn_row, text="▶  Start Verification", command=self.start_processing,
                                            height=38, font=("Segoe UI Semibold", 11), corner_radius=6)
        else:
            self._start_btn = tk.Button(btn_row, text="▶  Start Verification", command=self.start_processing,
                                        bg=COLORS["accent"], fg=COLORS["text"], font=FONT_BOLD, relief="flat",
                                        padx=16, pady=8, cursor="hand2")
        self._start_btn.pack(side="left")
        if CTK_AVAILABLE:
            self._stop_btn = ctk.CTkButton(btn_row, text="■  Stop", command=self.stop_processing,
                                           height=38, fg_color=COLORS["error"], hover_color=COLORS["error_dim"],
                                           font=("Segoe UI Semibold", 11), corner_radius=6)
        else:
            self._stop_btn = tk.Button(btn_row, text="■  Stop", command=self.stop_processing,
                                       bg=COLORS["error"], fg=COLORS["text"], font=FONT_BOLD, relief="flat",
                                       padx=16, pady=8, cursor="hand2")
        self._stop_btn.pack(side="left", padx=(8, 0))

    def _build_progress_section(self, parent):
        card = ModernCard(parent, "Progress", "📊")
        card.pack(fill="x", pady=(0, PAD))
        body = tk.Frame(card, bg=COLORS["card"], padx=PAD)
        body.pack(fill="x", pady=(0, PAD))
        pb_outer = tk.Frame(body, bg=COLORS["surface"], height=8)
        pb_outer.pack(fill="x", pady=(0, 8))
        self._progress_inner = tk.Frame(pb_outer, bg=COLORS["accent"], height=8, width=0)
        self._progress_inner.place(x=0, y=0, height=8)
        self._pb_container = pb_outer
        pct_row = tk.Frame(body, bg=COLORS["card"])
        pct_row.pack(fill="x")
        self._pct_lbl = tk.Label(pct_row, text="0%", bg=COLORS["card"],
                                 fg=COLORS["accent"], font=("Segoe UI Light", 28))
        self._pct_lbl.pack(side="left")
        self._cur_file_lbl = tk.Label(pct_row, text="No file being processed",
                                      bg=COLORS["card"], fg=COLORS["text_sec"],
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
        ctrl = tk.Frame(card, bg=COLORS["card"], padx=PAD)
        ctrl.pack(fill="x", pady=(0, 8))
        for text, cmd, color in [
            ("Refresh Lists", self.refresh_preview_lists, COLORS["cyan"]),
            ("Preview Selected", self.preview_selected_pdf, COLORS["accent"]),
            ("Open Output", self.open_output_folder, COLORS["card_hover"]),
        ]:
            if CTK_AVAILABLE:
                btn = ctk.CTkButton(ctrl, text=text, command=cmd, width=140, height=34,
                                    fg_color=color, corner_radius=6)
            else:
                btn = tk.Button(ctrl, text=text, command=cmd,
                                bg=color, fg=COLORS["text"], font=FONT_BODY, relief="flat",
                                padx=8, pady=4, cursor="hand2")
            btn.pack(side="left", padx=2)
        content = tk.Frame(card, bg=COLORS["card"])
        content.pack(fill="both", expand=True, padx=PAD, pady=(0, PAD))
        content.columnconfigure(0, weight=1)
        content.columnconfigure(1, weight=1)
        left_panel = tk.Frame(content, bg=COLORS["card"])
        left_panel.grid(row=0, column=0, sticky="nsew", padx=(0, 8), pady=(0, 8))
        tk.Label(left_panel, text="Matched PDFs", bg=COLORS["card"],
                 fg=COLORS["text"], font=FONT_BOLD).pack(anchor="w")
        self._success_list = tk.Listbox(
            left_panel, bg=COLORS["surface"], fg=COLORS["text"],
            selectbackground=COLORS["accent"], bd=0, relief="flat", activestyle="none")
        self._success_list.pack(fill="both", expand=True, pady=(8, 0))
        self._success_list.bind("<<ListboxSelect>>", lambda e: self._on_preview_select("success"))
        s_scroll = ttk.Scrollbar(left_panel, orient="vertical", command=self._success_list.yview)
        s_scroll.place(relx=1, rely=0, relheight=1, anchor="ne")
        self._success_list.configure(yscrollcommand=s_scroll.set)
        right_panel = tk.Frame(content, bg=COLORS["card"])
        right_panel.grid(row=0, column=1, sticky="nsew", pady=(0, 8))
        tk.Label(right_panel, text="Failed PDFs", bg=COLORS["card"],
                 fg=COLORS["text"], font=FONT_BOLD).pack(anchor="w")
        self._failed_list = tk.Listbox(
            right_panel, bg=COLORS["surface"], fg=COLORS["text"],
            selectbackground=COLORS["accent"], bd=0, relief="flat", activestyle="none")
        self._failed_list.pack(fill="both", expand=True, pady=(8, 0))
        self._failed_list.bind("<<ListboxSelect>>", lambda e: self._on_preview_select("failed"))
        f_scroll = ttk.Scrollbar(right_panel, orient="vertical", command=self._failed_list.yview)
        f_scroll.place(relx=1, rely=0, relheight=1, anchor="ne")
        self._failed_list.configure(yscrollcommand=f_scroll.set)
        self.preview_canvas = tk.Label(
            card,
            text="Select a matched or failed PDF from the lists to preview",
            bg=COLORS["surface"], fg=COLORS["text_sec"],
            font=("Segoe UI", 10), anchor="center",
        )
        self.preview_canvas.pack(fill="both", expand=True, padx=PAD, pady=(0, PAD))

    def _build_search_page(self):
        page = tk.Frame(self.content, bg=COLORS["bg"])
        self.pages["search"] = page
        th = tk.Frame(page, bg=COLORS["bg"])
        th.pack(fill="x", pady=(0, PAD))
        tk.Label(th, text="Search Records", bg=COLORS["bg"],
                 fg=COLORS["text"], font=FONT_HERO).pack(side="left")
        card = ModernCard(page, icon="🔍")
        card.pack(fill="both", expand=True)
        search_row = tk.Frame(card, bg=COLORS["card"], padx=PAD)
        search_row.pack(fill="x", pady=(0, 10))
        entry = tk.Entry(search_row, textvariable=self.search_var,
                         bg=COLORS["surface"], fg=COLORS["text"],
                         insertbackground=COLORS["accent"], relief="flat",
                         font=FONT_LARGE, bd=0)
        entry.pack(side="left", fill="x", expand=True, ipady=9, ipadx=10)
        entry.bind("<Return>", lambda e: self.search_records())
        if CTK_AVAILABLE:
            btn = ctk.CTkButton(search_row, text="Search", command=self.search_records,
                                width=110, height=38, corner_radius=6)
        else:
            btn = tk.Button(search_row, text="Search", command=self.search_records,
                            bg=COLORS["accent"], fg=COLORS["text"], font=FONT_BOLD,
                            relief="flat", padx=12, pady=6, cursor="hand2")
        btn.pack(side="left", padx=(8, 0))
        tk.Label(card, text="Search by Code, Name, or Aadhaar Number",
                 bg=COLORS["card"], fg=COLORS["text_muted"],
                 font=("Segoe UI", 9)).pack(anchor="w", padx=PAD, pady=(0, 8))
        tk.Frame(card, bg=COLORS["border_subtle"], height=1).pack(fill="x", padx=PAD)
        self.search_results = tk.Text(
            card, height=26, wrap="word",
            bg=COLORS["surface"], fg=COLORS["text"],
            insertbackground=COLORS["accent"],
            font=("Consolas", 10), bd=0, relief="flat",
            selectbackground=COLORS["border"],
            state="disabled",
        )
        self.search_results.pack(fill="both", expand=True, padx=PAD, pady=(8, PAD))
        self.search_results.tag_configure("header", foreground=COLORS["accent"],
                                          font=("Consolas", 10, "bold"))
        self.search_results.tag_configure("ok", foreground=COLORS["success"])
        self.search_results.tag_configure("fail", foreground=COLORS["error"])
        self.search_results.tag_configure("muted", foreground=COLORS["text_sec"])
        self.search_results.tag_configure("sep", foreground=COLORS["border"])

    def _build_settings_page(self):
        page = tk.Frame(self.content, bg=COLORS["bg"])
        self.pages["settings"] = page
        th = tk.Frame(page, bg=COLORS["bg"])
        th.pack(fill="x", pady=(0, PAD))
        tk.Label(th, text="Settings", bg=COLORS["bg"],
                 fg=COLORS["text"], font=FONT_HERO).pack(side="left")
        card = ModernCard(page, "OCR & Engine Configuration", "🛠")
        card.pack(fill="x", pady=(0, PAD))
        grid = tk.Frame(card, bg=COLORS["card"], padx=PAD)
        grid.pack(fill="x", pady=(0, PAD))
        grid.columnconfigure(1, weight=1)
        settings = [
            ("Tesseract Path", TESSERACT_CMD),
            ("Poppler Path", POPPLER_PATH),
            ("Name Match Threshold (%)", str(DEFAULT_NAME_MATCH_THRESHOLD)),
        ]
        self._setting_vars = {}
        for i, (lbl, val) in enumerate(settings):
            tk.Label(grid, text=lbl, bg=COLORS["card"], fg=COLORS["text_sec"],
                     font=FONT_BODY).grid(row=i, column=0, sticky="w", pady=6)
            v = tk.StringVar(value=val)
            self._setting_vars[lbl] = v
            entry = tk.Entry(grid, textvariable=v, bg=COLORS["surface"],
                             fg=COLORS["text"], insertbackground=COLORS["accent"],
                             relief="flat", font=FONT_BODY, bd=0)
            entry.grid(row=i, column=1, sticky="ew", padx=(12, 0), ipady=6)
        if CTK_AVAILABLE:
            apply_btn = ctk.CTkButton(card, text="Apply Settings", command=self._apply_settings,
                                      width=160, height=36, corner_radius=6)
        else:
            apply_btn = tk.Button(card, text="Apply Settings", command=self._apply_settings,
                                  bg=COLORS["accent"], fg=COLORS["text"], font=FONT_BOLD,
                                  relief="flat", padx=12, pady=6, cursor="hand2")
        apply_btn.pack(anchor="w", padx=PAD, pady=(0, PAD))
        about = ModernCard(page, "About", "ℹ")
        about.pack(fill="x")
        info = [
            (APP_NAME, APP_TAGLINE),
            ("Version", APP_VERSION),
            ("Framework", "CustomTkinter + Tkinter"),
            ("OCR", "Tesseract + pdfplumber"),
        ]
        body = tk.Frame(about, bg=COLORS["card"], padx=PAD)
        body.pack(fill="x", pady=(0, PAD))
        for k, v in info:
            row = tk.Frame(body, bg=COLORS["card"])
            row.pack(fill="x", pady=2)
            tk.Label(row, text=k, bg=COLORS["card"], fg=COLORS["text_sec"],
                     font=FONT_BODY, width=18, anchor="w").pack(side="left")
            tk.Label(row, text=v, bg=COLORS["card"], fg=COLORS["text"],
                     font=FONT_BODY, anchor="w").pack(side="left")

    def _apply_settings(self):
        global TESSERACT_CMD, POPPLER_PATH, DEFAULT_NAME_MATCH_THRESHOLD
        try:
            TESSERACT_CMD = self._setting_vars["Tesseract Path"].get()
            POPPLER_PATH = self._setting_vars["Poppler Path"].get()
            DEFAULT_NAME_MATCH_THRESHOLD = int(self._setting_vars["Name Match Threshold (%)"].get())
            pytesseract.pytesseract.tesseract_cmd = TESSERACT_CMD
            self.root.after(0, lambda: ToastNotification(self.root, "Settings applied successfully", "success"))
        except Exception as exc:
            self.root.after(0, lambda: ToastNotification(self.root, f"Settings error: {exc}", "error"))

    # ─── Browse helpers ────────────────────────────────────────────
    def browse_excel(self):
        p = filedialog.askopenfilename(filetypes=[("Excel Files", "*.xlsx *.xls")])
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

    # ─── Processing ─────────────────────────────────────────────────
    def start_processing(self):
        if self.is_running:
            return
        if not self.excel_path.get() or not os.path.isfile(self.excel_path.get()):
            self.root.after(0, lambda: ToastNotification(self.root, "Select a valid Excel file first", "warn"))
            return
        if not self.pdf_folder.get() or not os.path.isdir(self.pdf_folder.get()):
            self.root.after(0, lambda: ToastNotification(self.root, "Select a valid PDF source folder", "warn"))
            return
        if not self.success_folder.get() or not os.path.isdir(self.success_folder.get()):
            self.root.after(0, lambda: ToastNotification(self.root, "Select a valid success output folder", "warn"))
            return
        if not self.failed_folder.get() or not os.path.isdir(self.failed_folder.get()):
            self.root.after(0, lambda: ToastNotification(self.root, "Select a valid failed output folder", "warn"))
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
        self.root.after(0, lambda: ToastNotification(self.root, "Verification batch started", "info"))

    def stop_processing(self):
        if self.process_thread and self.is_running:
            self.process_thread.stop_event.set()
            self.root.after(0, lambda: ToastNotification(self.root, "Stop signal sent …", "warn"))

    def set_running(self, val):
        self.is_running = val
        if val:
            self.status_text.set("Processing …")
            self._status_dot.set_color(COLORS["warn"])
            if CTK_AVAILABLE:
                self._start_btn.configure(state="disabled")
            else:
                self._start_btn.config(state="disabled")
        else:
            self.status_text.set("Ready")
            self._status_dot.set_color(COLORS["success"])
            if CTK_AVAILABLE:
                self._start_btn.configure(state="normal")
            else:
                self._start_btn.config(state="normal")

    def _update_progress(self, processed, total, success, failed):
        pct = int((processed / total) * 100) if total else 0
        self._pct_lbl.configure(text=f"{pct}%")
        self.root.update_idletasks()
        full = self._pb_container.winfo_width()
        self._progress_inner.place(x=0, y=0, width=int(full*(pct/100)), height=8)
        for key, val in [("processed", processed), ("success", success),
                         ("failed", failed), ("remaining", max(0, total-processed))]:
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
        self.root.after(0, lambda: ToastNotification(self.root,
                          f"Done — {success} matched, {failed} failed", "success"))
        self.root.after(0, lambda: messagebox.showinfo(
            "Complete",
            f"Processing complete.\n\nTotal: {total}\n"
            f"Matched: {success}\nFailed: {failed}",
        ))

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

    # ─── Preview helpers ────────────────────────────────────────────
    def refresh_preview_lists(self):
        self._success_list.delete(0, tk.END)
        self._failed_list.delete(0, tk.END)
        self._selected_preview_file = None
        success_dir = self.success_folder.get()
        failed_dir = self.failed_folder.get()
        if success_dir and os.path.isdir(success_dir):
            for fn in sorted([f for f in os.listdir(success_dir) if Path(f).suffix.lower() == ".pdf"]):
                self._success_list.insert(tk.END, fn)
        if failed_dir and os.path.isdir(failed_dir):
            for fn in sorted([f for f in os.listdir(failed_dir) if Path(f).suffix.lower() == ".pdf"]):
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
        self.preview_canvas.configure(text=f"Selected:\n{file_name}", image="")

    def preview_selected_pdf(self):
        if self._selected_preview_file and os.path.isfile(self._selected_preview_file):
            self.show_pdf_preview(self._selected_preview_file)
        else:
            self.root.after(0, lambda: ToastNotification(self.root, "Select a PDF from the matched or failed list first", "warn"))

    def show_pdf_preview(self, pdf_path):
        try:
            if POPPLER_PATH and os.path.isdir(POPPLER_PATH):
                img = convert_from_path(pdf_path, dpi=100, poppler_path=POPPLER_PATH)[0]
            else:
                img = convert_from_path(pdf_path, dpi=100)[0]
            img.thumbnail((440, 400), Image.Resampling.LANCZOS)
            self._preview_photo = ImageTk.PhotoImage(img)
            self.preview_canvas.configure(image=self._preview_photo, text="")
        except Exception as exc:
            self.preview_canvas.configure(text=f"Preview error:\n{exc}", image="")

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
            self.root.after(0, lambda: ToastNotification(self.root, "Select a valid folder first", "warn"))
            return
        if platform.system() == "Windows":
            os.startfile(folder)
        elif platform.system() == "Darwin":
            os.system(f"open '{folder}'")
        else:
            os.system(f"xdg-open '{folder}'")

    # ─── Search ─────────────────────────────────────────────────────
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
            self.root.after(0, lambda: ToastNotification(self.root, "Select an Excel file first", "warn"))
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
                    stag = "ok" if "Matched" in status else "fail" if "Failed" in status else "muted"
                    sr.insert(tk.END, f"  {row['Code']}", "header")
                    sr.insert(tk.END, f"  │  {row['Student Name']}\n", "muted")
                    sr.insert(tk.END, f"  Aadhaar: {row['Aadhaar Number']}  │  ", "muted")
                    sr.insert(tk.END, f"Status: {status or '—'}\n", stag)
                    sr.insert(tk.END, f"  Scores: First={row.get('First_Name_Score',0)}  Middle={row.get('Middle_Name_Score',0)}  Surname={row.get('Surname_Score',0)}  Overall={row.get('Overall_Score',0)}\n", "muted")
                    sr.insert(tk.END, f"  Name Components Status: {row.get('Name_Components_Status', '')}\n", "muted")
                    if row.get("Failure Reason"):
                        sr.insert(tk.END, f"  Reason:  {row['Failure Reason']}\n", "fail")
                    if row.get("Scan Remark"):
                        sr.insert(tk.END, f"  Remark:  {row['Scan Remark']}\n", "warn")
                    sr.insert(tk.END, "  " + "─"*54 + "\n", "sep")
        except Exception as exc:
            self.root.after(0, lambda: ToastNotification(self.root, f"Search error: {exc}", "error"))
        sr.configure(state="disabled")

# ─────────────────────────────────────────────────────────────────────
# ENTRY POINT
# ─────────────────────────────────────────────────────────────────────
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
    style.configure("Vertical.TScrollbar",
                    background=COLORS["panel"], troughcolor=COLORS["surface"],
                    arrowcolor=COLORS["text_sec"], bordercolor=COLORS["surface"],
                    lightcolor=COLORS["panel"], darkcolor=COLORS["panel"])
    app = DocVerifyApp(root)
    root.mainloop()

if __name__ == "__main__":
    main()