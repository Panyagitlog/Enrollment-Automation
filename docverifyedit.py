#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
DocVerify Pro – Enterprise Edition
Fully thread‑safe, fast, and robust enrollment verification.

UI/UX REDESIGN NOTE:
All business logic, PDF/OCR extraction, Excel handling, name-matching,
verification rules, and threading/queue plumbing below are unchanged
from the original implementation. Only presentation-layer code
(everything from the "PREMIUM UI" section onward) has been redesigned.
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
from PIL import Image, ImageTk, ImageDraw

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
                    row_idx, status, reason, name_scores, extracted = result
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
        """Process a single PDF and return (row_idx, status, reason, name_scores, extracted)."""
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
            return None, "Failed", ["Enrollment code missing"], {}, extracted

        row_idx, status, reason, name_scores = verifier.verify(extracted)
        return row_idx, status, reason, name_scores, extracted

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

# ═══════════════════════════════════════════════════════════════════
# ╔═══════════════════════════════════════════════════════════════╗
# ║   PREMIUM UI — Ultra Premium Enterprise SaaS Redesign (2026)   ║
# ║   Everything below this banner is presentation-layer only.    ║
# ║   No business logic, extraction, OCR, Excel, verification,    ║
# ║   or threading code lives past this point.                    ║
# ╚═══════════════════════════════════════════════════════════════╝
# ═══════════════════════════════════════════════════════════════════

# ─────────────────────────────────────────────────────────────────────
# DESIGN TOKENS
# ─────────────────────────────────────────────────────────────────────
COLORS = {
    # Surfaces
    "bg":             "#F8FAFC",
    "bg_grad_top":    "#F5F7FF",
    "bg_grad_bot":    "#FAFBFF",
    "surface":        "#FFFFFF",
    "card":           "#FFFFFF",
    "card_alt":       "#F1F5F9",
    "card_hover":     "#FBFBFF",
    "sidebar":        "#FFFFFF",
    "sidebar_hover":  "#F1F4FF",
    "sidebar_active": "#EEF2FF",
    "shadow":         "#E1E6F0",
    "shadow_strong":  "#CBD3E6",

    # Borders
    "border":         "#E6E9F2",
    "border_soft":    "#EEF1F8",
    "border_focus":   "#6366F1",

    # Brand
    "primary":        "#6366F1",
    "primary_dark":   "#4F46E5",
    "primary_light":  "#818CF8",
    "secondary":      "#8B5CF6",
    "secondary_dark": "#7C3AED",
    "accent":         "#06B6D4",
    "accent_dark":    "#0891B2",

    # Status
    "success":        "#10B981",
    "success_dark":   "#059669",
    "success_bg":     "#ECFDF5",
    "warn":           "#F59E0B",
    "warn_dark":      "#D97706",
    "warn_bg":        "#FFFBEB",
    "error":          "#EF4444",
    "error_dark":     "#DC2626",
    "error_bg":       "#FEF2F2",

    # Text
    "text":           "#0F172A",
    "text_sec":       "#64748B",
    "text_muted":     "#94A3B8",
    "text_on_brand":  "#FFFFFF",

    # Console / "AI terminal"
    "console_bg":     "#0B1120",
    "console_bg2":    "#0F172A",
    "console_fg":     "#A5F3FC",
    "console_border": "#1E293B",
}

FONT_MONO   = ("Cascadia Mono", 9)
FONT_LABEL  = ("Segoe UI", 8)
FONT_BODY   = ("Segoe UI", 10)
FONT_BODY_S = ("Segoe UI", 9)
FONT_BOLD   = ("Segoe UI Semibold", 10)
FONT_LARGE  = ("Segoe UI", 12)
FONT_TITLE  = ("Segoe UI Semibold", 19)
FONT_HERO   = ("Segoe UI Semibold", 25)
FONT_BUTTON = ("Segoe UI Semibold", 10)
FONT_STAT   = ("Segoe UI Semibold", 26)

RADIUS = 16
RADIUS_SM = 12
RADIUS_PILL = 999
PAD = 18

import sys as _sys
if _sys.platform != "win32":
    # Graceful font fallback so the design still looks intentional
    # on non-Windows dev/test machines that lack Segoe UI / Cascadia.
    FONT_MONO   = ("Menlo", 9) if _sys.platform == "darwin" else ("DejaVu Sans Mono", 9)
    _fallback_ui = ("Helvetica Neue", 10) if _sys.platform == "darwin" else ("DejaVu Sans", 10)
    FONT_LABEL  = (_fallback_ui[0], 8)
    FONT_BODY   = (_fallback_ui[0], 10)
    FONT_BODY_S = (_fallback_ui[0], 9)
    FONT_BOLD   = (_fallback_ui[0], 10, "bold")
    FONT_LARGE  = (_fallback_ui[0], 12)
    FONT_TITLE  = (_fallback_ui[0], 19, "bold")
    FONT_HERO   = (_fallback_ui[0], 25, "bold")
    FONT_BUTTON = (_fallback_ui[0], 10, "bold")
    FONT_STAT   = (_fallback_ui[0], 26, "bold")


# ─────────────────────────────────────────────────────────────────────
# COLOR MATH HELPERS
# ─────────────────────────────────────────────────────────────────────
def hex_to_rgb(h):
    h = h.lstrip("#")
    return tuple(int(h[i:i + 2], 16) for i in (0, 2, 4))

def rgb_to_hex(rgb):
    r, g, b = (max(0, min(255, int(c))) for c in rgb)
    return f"#{r:02x}{g:02x}{b:02x}"

def blend(hex_a, hex_b, t):
    """Linear-interpolate between two hex colors. t=0 -> a, t=1 -> b."""
    a = hex_to_rgb(hex_a)
    b = hex_to_rgb(hex_b)
    return rgb_to_hex(tuple(a[i] + (b[i] - a[i]) * t for i in range(3)))

def lighten(hex_color, amt=0.18):
    return blend(hex_color, "#ffffff", amt)

def darken(hex_color, amt=0.18):
    return blend(hex_color, "#000000", amt)

def with_alpha_on(hex_color, bg_hex, alpha=0.12):
    """Simulate a translucent tint of hex_color sitting on top of bg_hex
    (Tk has no real alpha compositing for frame backgrounds, so we
    pre-blend to fake glassmorphism tints)."""
    return blend(bg_hex, hex_color, alpha)


# ─────────────────────────────────────────────────────────────────────
# PIL-BASED ROUNDED / GRADIENT IMAGE FACTORIES
# (Pillow is already a hard dependency of this app for PDF previews,
#  so this adds zero new third-party packages.)
# ─────────────────────────────────────────────────────────────────────
_IMAGE_CACHE = {}

def _rounded_mask(w, h, radius):
    key = ("mask", w, h, radius)
    if key in _IMAGE_CACHE:
        return _IMAGE_CACHE[key]
    mask = Image.new("L", (w, h), 0)
    d = ImageDraw.Draw(mask)
    d.rounded_rectangle([0, 0, w - 1, h - 1], radius=radius, fill=255)
    _IMAGE_CACHE[key] = mask
    return mask

def rounded_gradient_image(w, h, color_top, color_bottom, radius=RADIUS_SM, vertical=False):
    """A smooth two-color gradient clipped to a rounded rectangle."""
    key = ("grad", w, h, color_top, color_bottom, radius, vertical)
    if key in _IMAGE_CACHE:
        return _IMAGE_CACHE[key]
    top = hex_to_rgb(color_top)
    bot = hex_to_rgb(color_bottom)
    img = Image.new("RGB", (w, h), top)
    draw = ImageDraw.Draw(img)
    span = (h if vertical else w) - 1
    span = max(span, 1)
    for i in range(h if vertical else w):
        t = i / span
        r = int(top[0] + (bot[0] - top[0]) * t)
        g = int(top[1] + (bot[1] - top[1]) * t)
        b = int(top[2] + (bot[2] - top[2]) * t)
        if vertical:
            draw.line([(0, i), (w, i)], fill=(r, g, b))
        else:
            draw.line([(i, 0), (i, h)], fill=(r, g, b))
    img = img.convert("RGBA")
    img.putalpha(_rounded_mask(w, h, radius))
    _IMAGE_CACHE[key] = img
    return img

def rounded_flat_image(w, h, color, radius=RADIUS_SM, border_color=None, border_width=0):
    key = ("flat", w, h, color, radius, border_color, border_width)
    if key in _IMAGE_CACHE:
        return _IMAGE_CACHE[key]
    img = Image.new("RGBA", (w, h), (0, 0, 0, 0))
    draw = ImageDraw.Draw(img)
    draw.rounded_rectangle([0, 0, w - 1, h - 1], radius=radius, fill=hex_to_rgb(color) + (255,))
    if border_color and border_width > 0:
        draw.rounded_rectangle([0, 0, w - 1, h - 1], radius=radius,
                                outline=hex_to_rgb(border_color) + (255,), width=border_width)
    _IMAGE_CACHE[key] = img
    return img

def soft_glow_image(w, h, color, radius=RADIUS_PILL, rings=5, max_alpha=70):
    """Concentric rounded rectangles fading outward — a cheap 'glow'
    halo used behind primary CTA buttons / the AI status pill."""
    key = ("glow", w, h, color, radius, rings, max_alpha)
    if key in _IMAGE_CACHE:
        return _IMAGE_CACHE[key]
    img = Image.new("RGBA", (w, h), (0, 0, 0, 0))
    draw = ImageDraw.Draw(img)
    rgb = hex_to_rgb(color)
    for i in range(rings, 0, -1):
        inset = i * 2
        alpha = int(max_alpha * (1 - i / (rings + 1)))
        draw.rounded_rectangle([inset, inset, w - 1 - inset, h - 1 - inset],
                                radius=max(radius - inset, 2), fill=rgb + (alpha,))
    _IMAGE_CACHE[key] = img
    return img


# ─────────────────────────────────────────────────────────────────────
# GRADIENT BUTTON — primary CTAs (Start Verification, Stop, Search …)
# Real gradient fill + rounded corners + hover/disabled/loading states,
# rendered once as a cached PIL image (cheap on memory & CPU).
# ─────────────────────────────────────────────────────────────────────
class GradientButton(tk.Canvas):
    def __init__(self, parent, text, command=None, width=200, height=44,
                 color_top=None, color_bottom=None, text_color=None,
                 font=FONT_BUTTON, radius=RADIUS_SM, icon="", **kw):
        bg = kw.pop("bg", None) or _bg_of(parent)
        super().__init__(parent, width=width, height=height, bg=bg,
                          highlightthickness=0, bd=0, **kw)
        self.command = command
        self._enabled = True
        self._loading = False
        self._base_text = text
        self._icon = icon
        self._w, self._h = width, height
        self._color_top = color_top or COLORS["primary"]
        self._color_bottom = color_bottom or COLORS["secondary"]
        self._text_color = text_color or COLORS["text_on_brand"]
        self._radius = radius
        self._font = font

        self._img_normal = ImageTk.PhotoImage(
            rounded_gradient_image(width, height, self._color_top, self._color_bottom, radius, vertical=True))
        self._img_hover = ImageTk.PhotoImage(
            rounded_gradient_image(width, height, lighten(self._color_top, 0.10),
                                    lighten(self._color_bottom, 0.10), radius, vertical=True))
        self._img_press = ImageTk.PhotoImage(
            rounded_gradient_image(width, height, darken(self._color_top, 0.08),
                                    darken(self._color_bottom, 0.08), radius, vertical=True))
        self._img_disabled = ImageTk.PhotoImage(
            rounded_flat_image(width, height, COLORS["border"], radius))

        self._img_id = self.create_image(0, 0, anchor="nw", image=self._img_normal)
        label = f"{icon}  {text}" if icon else text
        self._text_id = self.create_text(width // 2, height // 2, text=label,
                                          fill=self._text_color, font=font)

        self.bind("<Enter>", self._on_enter)
        self.bind("<Leave>", self._on_leave)
        self.bind("<ButtonPress-1>", self._on_press)
        self.bind("<ButtonRelease-1>", self._on_release)

    def _on_enter(self, _e=None):
        if self._enabled and not self._loading:
            self.itemconfig(self._img_id, image=self._img_hover)
            self.configure(cursor="hand2")

    def _on_leave(self, _e=None):
        if self._enabled and not self._loading:
            self.itemconfig(self._img_id, image=self._img_normal)

    def _on_press(self, _e=None):
        if self._enabled and not self._loading:
            self.itemconfig(self._img_id, image=self._img_press)

    def _on_release(self, e=None):
        if not (self._enabled and not self._loading):
            return
        self.itemconfig(self._img_id, image=self._img_hover)
        if self.command:
            self.command()

    def set_enabled(self, val: bool):
        self._enabled = val
        self.itemconfig(self._img_id, image=self._img_normal if val else self._img_disabled)
        self.itemconfig(self._text_id, fill=self._text_color if val else COLORS["text_muted"])
        self.configure(cursor="hand2" if val else "arrow")

    def set_loading(self, val: bool, loading_text="Working…"):
        self._loading = val
        if val:
            self.itemconfig(self._text_id, text=f"⏳  {loading_text}")
            self.itemconfig(self._img_id, image=self._img_press)
        else:
            label = f"{self._icon}  {self._base_text}" if self._icon else self._base_text
            self.itemconfig(self._text_id, text=label)
            self.itemconfig(self._img_id, image=self._img_normal if self._enabled else self._img_disabled)

    def set_text(self, text):
        self._base_text = text
        if not self._loading:
            label = f"{self._icon}  {text}" if self._icon else text
            self.itemconfig(self._text_id, text=label)


class SoftButton(tk.Canvas):
    """Lighter secondary/ghost action button — flat rounded fill,
    subtle hover lighten, used for Browse / Refresh / Open Output etc."""
    def __init__(self, parent, text, command=None, width=140, height=36,
                 color=None, text_color=None, font=FONT_BODY_S, radius=RADIUS_SM,
                 icon="", outline=False, **kw):
        bg = kw.pop("bg", None) or _bg_of(parent)
        super().__init__(parent, width=width, height=height, bg=bg,
                          highlightthickness=0, bd=0, **kw)
        self.command = command
        self._enabled = True
        base = color or COLORS["card_alt"]
        self._text_color = text_color or COLORS["text"]
        if outline:
            self._img_normal = ImageTk.PhotoImage(
                rounded_flat_image(width, height, COLORS["card"], radius,
                                    border_color=COLORS["border"], border_width=1))
            self._img_hover = ImageTk.PhotoImage(
                rounded_flat_image(width, height, COLORS["card_hover"], radius,
                                    border_color=COLORS["primary"], border_width=1))
        else:
            self._img_normal = ImageTk.PhotoImage(rounded_flat_image(width, height, base, radius))
            self._img_hover = ImageTk.PhotoImage(rounded_flat_image(width, height, lighten(base, 0.35) if base != COLORS["card_alt"] else "#E7EBFB", radius))
        self._img_id = self.create_image(0, 0, anchor="nw", image=self._img_normal)
        label = f"{icon}  {text}" if icon else text
        self._text_id = self.create_text(width // 2, height // 2, text=label,
                                          fill=self._text_color, font=font)
        self.bind("<Enter>", self._on_enter)
        self.bind("<Leave>", self._on_leave)
        self.bind("<ButtonRelease-1>", self._on_release)

    def _on_enter(self, _e=None):
        if self._enabled:
            self.itemconfig(self._img_id, image=self._img_hover)
            self.configure(cursor="hand2")

    def _on_leave(self, _e=None):
        if self._enabled:
            self.itemconfig(self._img_id, image=self._img_normal)

    def _on_release(self, _e=None):
        if self._enabled and self.command:
            self.command()

    def set_enabled(self, val):
        self._enabled = val
        self.configure(cursor="hand2" if val else "arrow")


def _bg_of(widget):
    """Best-effort lookup of a widget's background color, falling back
    to the app background. Used so canvases blend seamlessly into
    whatever parent frame they sit on."""
    try:
        bg = widget.cget("bg")
        if bg:
            return bg
    except Exception:
        pass
    try:
        bg = widget.cget("fg_color")
        if isinstance(bg, str) and bg:
            return bg
    except Exception:
        pass
    return COLORS["bg"]


# ─────────────────────────────────────────────────────────────────────
# ANIMATED COUNTER / PULSING STATUS DOT
# ─────────────────────────────────────────────────────────────────────
class AnimatedCounter:
    def __init__(self, label_widget, duration_ms=550, steps=18):
        self.label = label_widget
        self.duration = duration_ms
        self.steps = steps
        self._current = 0
        self._target = 0
        self._job = None

    def set_value(self, new_val, suffix=""):
        if self._job:
            try:
                self.label.after_cancel(self._job)
            except Exception:
                pass
        self._suffix = suffix
        self._target = new_val
        self._animate(self._current, new_val, self.steps)

    def _animate(self, start, end, remaining):
        if remaining <= 0 or start == end:
            self._current = end
            self.label.configure(text=f"{end}{getattr(self, '_suffix', '')}")
            return
        # ease-out: bigger jumps early, settle near the end
        t = 1 - (remaining / self.steps)
        eased = 1 - (1 - t) ** 2
        nxt = int(start + (end - start) * (eased + (1 / self.steps)))
        nxt = end if (end > start and nxt > end) or (end < start and nxt < end) else nxt
        self._current = nxt
        self.label.configure(text=f"{nxt}{getattr(self, '_suffix', '')}")
        delay = max(self.duration // self.steps, 12)
        self._job = self.label.after(delay, lambda: self._animate(nxt, end, remaining - 1))


class PulsingDot(tk.Canvas):
    """Soft breathing status dot with an optional glow halo."""
    def __init__(self, parent, color=COLORS["success"], size=10, glow=True, **kw):
        bg = kw.pop("bg", None) or _bg_of(parent)
        pad = 6 if glow else 0
        super().__init__(parent, width=size + pad * 2, height=size + pad * 2,
                          bg=bg, highlightthickness=0, **kw)
        self.color = color
        self.size = size
        self.pad = pad
        self.glow = glow
        self._phase = 0.0
        self._running = True
        self._draw()
        self._animate()

    def _draw(self):
        s, p = self.size, self.pad
        alpha = 0.55 + 0.45 * math.sin(self._phase)
        r, g, b = hex_to_rgb(self.color)
        core = rgb_to_hex((r * alpha, g * alpha, b * alpha))
        self.delete("all")
        if self.glow:
            glow_alpha = 0.12 + 0.10 * math.sin(self._phase)
            glow_col = rgb_to_hex((
                r * glow_alpha + 248 * (1 - glow_alpha),
                g * glow_alpha + 250 * (1 - glow_alpha),
                b * glow_alpha + 252 * (1 - glow_alpha),
            ))
            self.create_oval(0, 0, s + p * 2, s + p * 2, fill=glow_col, outline="")
        self.create_oval(p, p, p + s, p + s, fill=core, outline="")

    def _animate(self):
        if not self._running:
            return
        self._phase += 0.16
        self._draw()
        self.after(70, self._animate)

    def set_color(self, color):
        self.color = color

    def stop(self):
        self._running = False


# ─────────────────────────────────────────────────────────────────────
# PANEL — premium section card (shadow + rounded body), used for every
# major content block (Configuration, Progress, Activity Log, etc).
# Built with a robust pack()-based "offset shadow" technique so it
# works correctly for both fixed-height AND expand=True content,
# regardless of whether CustomTkinter is installed.
# ─────────────────────────────────────────────────────────────────────
class Panel(tk.Frame):
    def __init__(self, parent, title="", icon="", subtitle="", accent=None, **kw):
        outer_bg = _bg_of(parent)
        super().__init__(parent, bg=outer_bg, **kw)
        self._accent = accent or COLORS["primary"]

        shadow = tk.Frame(self, bg=COLORS["shadow"])
        shadow.pack(fill="both", expand=True)
        self.body = tk.Frame(shadow, bg=COLORS["card"], highlightthickness=1,
                              highlightbackground=COLORS["border"], highlightcolor=COLORS["border"])
        self.body.pack(fill="both", expand=True, padx=(0, 3), pady=(0, 3))

        if title:
            top_accent = tk.Frame(self.body, bg=self._accent, height=3)
            top_accent.pack(fill="x", side="top")
            hdr = tk.Frame(self.body, bg=COLORS["card"])
            hdr.pack(fill="x", padx=PAD, pady=(14, 8))
            if icon:
                chip = tk.Label(hdr, text=icon, bg=with_alpha_on(self._accent, COLORS["card"], 0.14),
                                 fg=self._accent, font=("Segoe UI Emoji", 12), width=2, height=1)
                chip.pack(side="left", padx=(0, 10))
            title_box = tk.Frame(hdr, bg=COLORS["card"])
            title_box.pack(side="left", fill="x", expand=True)
            tk.Label(title_box, text=title, bg=COLORS["card"], fg=COLORS["text"],
                     font=FONT_BOLD).pack(anchor="w")
            if subtitle:
                tk.Label(title_box, text=subtitle, bg=COLORS["card"], fg=COLORS["text_muted"],
                         font=FONT_LABEL).pack(anchor="w")
            tk.Frame(self.body, bg=COLORS["border_soft"], height=1).pack(fill="x", padx=PAD, pady=(0, 4))

    def content(self):
        return self.body


# ─────────────────────────────────────────────────────────────────────
# STAT CHIP — premium animated KPI card with icon badge + mini sparkline
# ─────────────────────────────────────────────────────────────────────
class StatChip(tk.Frame):
    def __init__(self, parent, label, color, icon="", **kw):
        outer_bg = _bg_of(parent)
        super().__init__(parent, bg=outer_bg, **kw)
        self._color = color
        self._history = []

        shadow = tk.Frame(self, bg=COLORS["shadow"])
        shadow.pack(fill="both", expand=True)
        body = tk.Frame(shadow, bg=COLORS["card"], highlightthickness=1,
                         highlightbackground=COLORS["border"])
        body.pack(fill="both", expand=True, padx=(0, 3), pady=(0, 3))
        inner = tk.Frame(body, bg=COLORS["card"], padx=16, pady=14)
        inner.pack(fill="both", expand=True)

        top = tk.Frame(inner, bg=COLORS["card"])
        top.pack(fill="x")
        badge = tk.Canvas(top, width=34, height=34, bg=COLORS["card"], highlightthickness=0)
        badge.pack(side="left")
        badge.create_oval(1, 1, 33, 33, fill=with_alpha_on(color, COLORS["card"], 0.16), outline="")
        badge.create_text(17, 17, text=icon, font=("Segoe UI Emoji", 13))
        tk.Label(top, text=label, bg=COLORS["card"], fg=COLORS["text_sec"],
                 font=FONT_BODY_S).pack(side="left", padx=(8, 0))
        self._spark = tk.Canvas(top, width=46, height=20, bg=COLORS["card"], highlightthickness=0)
        self._spark.pack(side="right", anchor="e")

        self.value_lbl = tk.Label(inner, text="0", bg=COLORS["card"], fg=color, font=FONT_STAT)
        self.value_lbl.pack(anchor="w", pady=(6, 0))
        self.counter = AnimatedCounter(self.value_lbl)

    def set_value(self, v):
        self.counter.set_value(v)
        self._history.append(v)
        if len(self._history) > 24:
            self._history.pop(0)
        self._redraw_spark()

    def _redraw_spark(self):
        c = self._spark
        c.delete("all")
        pts = self._history
        if len(pts) < 2:
            return
        lo, hi = min(pts), max(pts)
        span = max(hi - lo, 1)
        w, h = 46, 20
        step = w / (len(pts) - 1)
        coords = []
        for i, v in enumerate(pts):
            x = i * step
            y = h - 2 - ((v - lo) / span) * (h - 4)
            coords.extend([x, y])
        if len(coords) >= 4:
            c.create_line(*coords, fill=self._color, width=2, smooth=True, capstyle="round")


# ─────────────────────────────────────────────────────────────────────
# FLOATING-LABEL PATH FIELD — modern rounded input with animated
# floating label, focus glow border, and a live validation dot.
# ─────────────────────────────────────────────────────────────────────
class FloatingPathField(tk.Frame):
    def __init__(self, parent, label, variable, browse_cmd, validate_fn=None,
                 drop_enabled=False, height=58, **kw):
        outer_bg = _bg_of(parent)
        super().__init__(parent, bg=outer_bg, **kw)
        self.variable = variable
        self.validate_fn = validate_fn or (lambda p: bool(p) and os.path.exists(p))
        self.label_text = label
        self._height = height
        self._focused = False

        self.canvas = tk.Canvas(self, height=height, bg=outer_bg, highlightthickness=0)
        self.canvas.pack(fill="x")
        self._bg_id = None
        self._label_id = None
        self._dot_id = None

        self.entry = tk.Entry(self.canvas, textvariable=variable, bg=COLORS["card"],
                               fg=COLORS["text"], insertbackground=COLORS["primary"],
                               relief="flat", font=FONT_BODY, bd=0,
                               highlightthickness=0)
        self._entry_win = self.canvas.create_window(0, 0, anchor="w", window=self.entry)

        self.browse_btn = SoftButton(self.canvas, "Browse", command=browse_cmd, width=84, height=34,
                                      icon="📁", outline=True)
        self._btn_win = self.canvas.create_window(0, 0, anchor="e", window=self.browse_btn)

        self.canvas.bind("<Configure>", self._redraw)
        self.entry.bind("<FocusIn>", self._on_focus_in)
        self.entry.bind("<FocusOut>", self._on_focus_out)
        self._var_trace = variable.trace_add("write", lambda *a: self._update_validation())

        if drop_enabled and dnd_available:
            try:
                self.entry.drop_target_register(DND_FILES)
                self.entry.dnd_bind("<<Drop>>", browse_cmd)
            except Exception:
                pass

        self.after(30, self._update_validation)

    def _redraw(self, _e=None):
        w = max(self.canvas.winfo_width(), 40)
        h = self._height
        self.canvas.delete("bg")
        border = COLORS["border_focus"] if self._focused else COLORS["border"]
        bw = 2 if self._focused else 1
        img = rounded_flat_image(w, h - 18, COLORS["card"], radius=12,
                                  border_color=border, border_width=bw)
        self._bg_photo = ImageTk.PhotoImage(img)
        self._bg_id = self.canvas.create_image(0, 18, anchor="nw", image=self._bg_photo, tags="bg")
        self.canvas.tag_lower("bg")

        self.canvas.coords(self._entry_win, 38, h - 18 + (h - 18) // 2 + 2)
        self.entry.configure(width=1)
        self.canvas.itemconfig(self._entry_win, width=w - 130)
        self.canvas.coords(self._btn_win, w - 12, 18 + (h - 18) // 2)

        if self._dot_id is None:
            self._dot_id = self.canvas.create_oval(16, 0, 24, 0, outline="", tags="dot")
        self._position_label()
        self._update_validation()

    def _position_label(self):
        w = max(self.canvas.winfo_width(), 40)
        focused_or_filled = self._focused or bool(self.variable.get())
        y = 9 if focused_or_filled else 18 + (self._height - 18) // 2
        size = 8 if focused_or_filled else 10
        color = COLORS["primary"] if self._focused else COLORS["text_muted"]
        font = FONT_LABEL if focused_or_filled else FONT_BODY_S
        if self._label_id is None:
            self._label_id = self.canvas.create_text(38, y, anchor="w", text=self.label_text,
                                                       fill=color, font=font)
        else:
            self.canvas.coords(self._label_id, 38, y)
            self.canvas.itemconfig(self._label_id, fill=color, font=font)

    def _on_focus_in(self, _e=None):
        self._focused = True
        self._redraw()

    def _on_focus_out(self, _e=None):
        self._focused = False
        self._redraw()

    def _update_validation(self):
        ok = self.validate_fn(self.variable.get())
        has_value = bool(self.variable.get())
        color = COLORS["success"] if ok else (COLORS["error"] if has_value else COLORS["text_muted"])
        w = max(self.canvas.winfo_width(), 40)
        x = w - 108
        if self._dot_id is not None:
            self.canvas.coords(self._dot_id, x, self._height // 2 - 4, x + 8, self._height // 2 + 4)
            self.canvas.itemconfig(self._dot_id, fill=color)


# ─────────────────────────────────────────────────────────────────────
# SIDEBAR NAV ITEM — pill active-state, collapsible to icon-only rail
# ─────────────────────────────────────────────────────────────────────
class SidebarItem(tk.Frame):
    def __init__(self, parent, label, icon, command, active=False, **kw):
        super().__init__(parent, bg=COLORS["sidebar_active"] if active else COLORS["sidebar"],
                         cursor="hand2", pady=0, **kw)
        self._active = active
        self._command = command
        self._collapsed = False
        self._label_text = label

        accent_bar = tk.Frame(self, bg=COLORS["primary"] if active else COLORS["sidebar"], width=3)
        accent_bar.pack(side="left", fill="y")
        self._bar = accent_bar

        inner = tk.Frame(self, bg=self.cget("bg"), padx=14, pady=11)
        inner.pack(side="left", fill="x", expand=True)
        self._inner = inner
        self._icon_lbl = tk.Label(inner, text=icon, bg=inner.cget("bg"),
                                  fg=COLORS["primary"] if active else COLORS["text_sec"],
                                  font=("Segoe UI Emoji", 13))
        self._icon_lbl.pack(side="left", padx=(0, 10))
        self._text_lbl = tk.Label(inner, text=label, bg=inner.cget("bg"),
                                  fg=COLORS["text"] if active else COLORS["text_sec"],
                                  font=FONT_BOLD if active else FONT_BODY)
        self._text_lbl.pack(side="left")

        for w in [self, inner, self._icon_lbl, self._text_lbl]:
            w.bind("<Button-1>", self._click)
            w.bind("<Enter>", self._hover_on)
            w.bind("<Leave>", self._hover_off)

    def _click(self, _e):
        if self._command:
            self._command()

    def _hover_on(self, _e):
        if not self._active:
            bg = COLORS["sidebar_hover"]
            self.configure(bg=bg)
            self._inner.configure(bg=bg)
            self._icon_lbl.configure(bg=bg)
            self._text_lbl.configure(bg=bg)

    def _hover_off(self, _e):
        if not self._active:
            bg = COLORS["sidebar"]
            self.configure(bg=bg)
            self._inner.configure(bg=bg)
            self._icon_lbl.configure(bg=bg)
            self._text_lbl.configure(bg=bg)

    def set_active(self, val):
        self._active = val
        bg = COLORS["sidebar_active"] if val else COLORS["sidebar"]
        self.configure(bg=bg)
        self._inner.configure(bg=bg)
        self._icon_lbl.configure(bg=bg, fg=COLORS["primary"] if val else COLORS["text_sec"])
        self._text_lbl.configure(bg=bg, fg=COLORS["text"] if val else COLORS["text_sec"],
                                  font=FONT_BOLD if val else FONT_BODY)
        self._bar.configure(bg=COLORS["primary"] if val else self.cget("bg"))

    def set_collapsed(self, collapsed: bool):
        self._collapsed = collapsed
        if collapsed:
            self._text_lbl.pack_forget()
        else:
            if not self._text_lbl.winfo_ismapped():
                self._text_lbl.pack(side="left")


# ─────────────────────────────────────────────────────────────────────
# TERMINAL CONSOLE — dark "AI activity stream" panel with syntax tags
# ─────────────────────────────────────────────────────────────────────
class TerminalConsole(tk.Frame):
    def __init__(self, parent, **kw):
        super().__init__(parent, bg=COLORS["console_bg"], **kw)
        hdr = tk.Frame(self, bg=COLORS["console_bg2"], pady=8, padx=PAD)
        hdr.pack(fill="x")
        for d in [COLORS["error"], COLORS["warn"], COLORS["success"]]:
            dot = tk.Canvas(hdr, width=10, height=10, bg=COLORS["console_bg2"], highlightthickness=0)
            dot.create_oval(1, 1, 9, 9, fill=d, outline="")
            dot.pack(side="left", padx=2)
        tk.Label(hdr, text="Activity Stream", bg=COLORS["console_bg2"],
                 fg="#CBD5E1", font=("Segoe UI Semibold", 9)).pack(side="left", padx=(10, 0))
        ai_chip = tk.Label(hdr, text="✦ AI-assisted parsing", bg=with_alpha_on(COLORS["accent"], COLORS["console_bg2"], 0.30),
                            fg=COLORS["accent"], font=("Segoe UI", 8), padx=8, pady=2)
        ai_chip.pack(side="right")

        self.text = tk.Text(
            self, height=12, wrap="word",
            bg=COLORS["console_bg"], fg=COLORS["console_fg"],
            insertbackground=COLORS["accent"],
            font=FONT_MONO, bd=0, relief="flat",
            selectbackground=COLORS["console_border"],
            state="disabled",
        )
        self.text.pack(fill="both", expand=True, padx=1, pady=1)
        sb = ttk.Scrollbar(self, orient="vertical", command=self.text.yview)
        sb.place(relx=1, rely=0, relheight=1, anchor="ne")
        self.text.configure(yscrollcommand=sb.set)
        self.text.tag_configure("ts", foreground="#475569", font=FONT_MONO)
        self.text.tag_configure("ok", foreground=COLORS["success"])
        self.text.tag_configure("fail", foreground="#F87171")
        self.text.tag_configure("warn", foreground=COLORS["warn"])
        self.text.tag_configure("info", foreground=COLORS["console_fg"])
        self.text.tag_configure("section", foreground=COLORS["primary_light"],
                                font=("Cascadia Mono", 9, "bold"))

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


# ─────────────────────────────────────────────────────────────────────
# TOAST NOTIFICATION — glass card, slide-in from the right edge
# ─────────────────────────────────────────────────────────────────────
class ToastNotification:
    def __init__(self, parent, message, kind="info", duration=3500):
        colors = {"info": COLORS["primary"], "success": COLORS["success"],
                  "error": COLORS["error"], "warn": COLORS["warn"]}
        icons = {"info": "ℹ", "success": "✓", "error": "✗", "warn": "⚠"}
        color = colors.get(kind, COLORS["primary"])
        icon = icons.get(kind, "ℹ")

        self.win = tk.Toplevel(parent)
        self.win.overrideredirect(True)
        self.win.attributes("-topmost", True)
        try:
            self.win.attributes("-alpha", 0.0)
        except Exception:
            pass

        w, h = 360, 60
        sw = parent.winfo_screenwidth()
        sh = parent.winfo_screenheight()
        final_x = sw - w - 28
        start_x = sw + 10
        y = sh - 200
        self.win.geometry(f"{w}x{h}+{start_x}+{y}")
        self.win.configure(bg=_bg_of(parent))

        canvas = tk.Canvas(self.win, width=w, height=h, bg=_bg_of(parent), highlightthickness=0)
        canvas.pack(fill="both", expand=True)
        bg_img = rounded_flat_image(w - 4, h - 4, COLORS["card"], radius=14,
                                     border_color=COLORS["border"], border_width=1)
        self._bg_photo = ImageTk.PhotoImage(bg_img)
        canvas.create_image(2, 2, anchor="nw", image=self._bg_photo)
        canvas.create_oval(16, h // 2 - 15, 16 + 30, h // 2 + 15, fill=with_alpha_on(color, COLORS["card"], 0.16), outline="")
        canvas.create_text(31, h // 2, text=icon, fill=color, font=("Segoe UI", 13, "bold"))
        canvas.create_text(58, h // 2, text=message, fill=COLORS["text"], font=FONT_BODY,
                            anchor="w", width=w - 76)

        self._x = start_x
        self._final_x = final_x
        self._y = y
        self._slide(duration)

    def _slide(self, duration, step=0):
        steps = 10
        if step <= steps:
            t = step / steps
            eased = 1 - (1 - t) ** 3
            x = int(self._x + (self._final_x - self._x) * eased)
            try:
                self.win.geometry(f"+{x}+{self._y}")
                self.win.attributes("-alpha", min(1.0, (step + 1) / steps))
            except Exception:
                pass
            self.win.after(16, lambda: self._slide(duration, step + 1))
        else:
            self.win.after(duration, self._fade)

    def _fade(self):
        try:
            self.win.destroy()
        except Exception:
            pass


# ─────────────────────────────────────────────────────────────────────
# SPLASH SCREEN — gradient brand mark + animated progress sweep
# ─────────────────────────────────────────────────────────────────────
class SplashScreen:
    def __init__(self, parent):
        self.win = tk.Toplevel(parent)
        self.win.overrideredirect(True)
        w, h = 480, 300
        sw = parent.winfo_screenwidth()
        sh = parent.winfo_screenheight()
        self.win.geometry(f"{w}x{h}+{(sw - w) // 2}+{(sh - h) // 2}")
        self.win.attributes("-topmost", True)
        self.win.configure(bg=COLORS["bg"])

        cv = tk.Canvas(self.win, width=w, height=h, bg=COLORS["bg"], highlightthickness=0)
        cv.pack(fill="both", expand=True)
        bg_img = rounded_gradient_image(w, h, COLORS["bg_grad_top"], "#EEF2FF", radius=0, vertical=True)
        self._bg_photo = ImageTk.PhotoImage(bg_img)
        cv.create_image(0, 0, anchor="nw", image=self._bg_photo)

        orb = rounded_gradient_image(76, 76, COLORS["primary"], COLORS["secondary"], radius=22, vertical=True)
        self._orb_photo = ImageTk.PhotoImage(orb)
        cv.create_image(w // 2 - 38, 70, anchor="nw", image=self._orb_photo)
        cv.create_text(w // 2, 108, text="⬡", fill="white", font=("Segoe UI Emoji", 26))
        cv.create_text(w // 2, 168, text=APP_NAME, fill=COLORS["text"],
                       font=("Segoe UI Semibold", 22), anchor="center")
        cv.create_text(w // 2, 194, text=APP_TAGLINE, fill=COLORS["text_sec"],
                       font=("Segoe UI", 10), anchor="center")

        track = (40, 232, w - 40, 244)
        cv.create_rectangle(*track, fill=COLORS["border_soft"], outline="", width=0)
        self.bar = cv.create_rectangle(40, 232, 40, 244, fill=COLORS["primary"], outline="")
        self.cv = cv
        self.w = w
        self._progress = 0
        self._animate()

    def _animate(self):
        if self._progress >= self.w - 80:
            self.win.destroy()
            return
        self._progress += 14
        t = self._progress / (self.w - 80)
        color = blend(COLORS["primary"], COLORS["secondary"], min(t, 1.0))
        self.cv.itemconfig(self.bar, fill=color)
        self.cv.coords(self.bar, 40, 232, 40 + self._progress, 244)
        self.win.after(18, self._animate)


# ─────────────────────────────────────────────────────────────────────
# AI-FLAVORED INSIGHT WIDGETS (UI ONLY)
# These read numbers that already flow through the existing
# progress_queue / counters — they introduce no new backend state,
# no new analysis, and no change to verification results. They simply
# present the same data the app already tracks in a more useful way.
# ─────────────────────────────────────────────────────────────────────
class AIStatusPill(tk.Frame):
    """Topbar indicator — pulses while a batch is running."""
    def __init__(self, parent, **kw):
        bg = kw.pop("bg", None) or _bg_of(parent)
        super().__init__(parent, bg=bg, **kw)
        self.dot = PulsingDot(self, color=COLORS["text_muted"], size=8, glow=True, bg=bg)
        self.dot.pack(side="left", padx=(0, 6))
        self.label = tk.Label(self, text="AI Verification Engine — Idle",
                               bg=bg, fg=COLORS["text_sec"], font=FONT_LABEL)
        self.label.pack(side="left")

    def set_state(self, running: bool):
        if running:
            self.dot.set_color(COLORS["accent"])
            self.label.configure(text="AI Verification Engine — Processing", fg=COLORS["accent_dark"])
        else:
            self.dot.set_color(COLORS["success"])
            self.label.configure(text="AI Verification Engine — Ready", fg=COLORS["text_sec"])


class ConfidenceGauge(tk.Canvas):
    """Donut gauge — 'Verification Confidence' = live success rate %."""
    def __init__(self, parent, size=108, thickness=11, color=None, label="Confidence", **kw):
        bg = kw.pop("bg", None) or _bg_of(parent)
        super().__init__(parent, width=size, height=size, bg=bg, highlightthickness=0, **kw)
        self.size = size
        self.thickness = thickness
        self.color = color or COLORS["primary"]
        self._label = label
        self._pct = 0
        self._redraw()

    def _redraw(self):
        s, t = self.size, self.thickness
        self.delete("all")
        self.create_arc(t / 2, t / 2, s - t / 2, s - t / 2, start=90, extent=359.99,
                         style="arc", outline=COLORS["border_soft"], width=t)
        if self._pct > 0:
            extent = -359.99 * (self._pct / 100)
            color = blend(COLORS["error"], self.color, self._pct / 100)
            self.create_arc(t / 2, t / 2, s - t / 2, s - t / 2, start=90, extent=extent,
                             style="arc", outline=color, width=t)
        self.create_text(s / 2, s / 2 - 7, text=f"{int(self._pct)}%",
                          font=("Segoe UI Semibold", 19), fill=COLORS["text"])
        self.create_text(s / 2, s / 2 + 15, text=self._label, font=FONT_LABEL, fill=COLORS["text_muted"])

    def set_value(self, pct):
        self._pct = max(0.0, min(100.0, pct))
        self._redraw()


class HealthScoreCard(tk.Frame):
    """'AI Processing Health' grade derived from the same live success rate."""
    def __init__(self, parent, **kw):
        outer_bg = kw.pop("bg", None) or _bg_of(parent)
        super().__init__(parent, bg=outer_bg, **kw)
        shadow = tk.Frame(self, bg=COLORS["shadow"])
        shadow.pack(fill="both", expand=True)
        body = tk.Frame(shadow, bg=COLORS["card"], highlightthickness=1, highlightbackground=COLORS["border"])
        body.pack(fill="both", expand=True, padx=(0, 3), pady=(0, 3))
        inner = tk.Frame(body, bg=COLORS["card"], padx=16, pady=14)
        inner.pack(fill="both", expand=True)
        top = tk.Frame(inner, bg=COLORS["card"])
        top.pack(fill="x")
        tk.Label(top, text="🧠", bg=COLORS["card"], font=("Segoe UI Emoji", 14)).pack(side="left")
        tk.Label(top, text="AI Processing Health", bg=COLORS["card"], fg=COLORS["text_sec"],
                 font=FONT_BODY_S).pack(side="left", padx=(8, 0))
        self.grade_lbl = tk.Label(inner, text="—", bg=COLORS["card"], fg=COLORS["text_muted"],
                                   font=("Segoe UI Semibold", 24))
        self.grade_lbl.pack(anchor="w", pady=(8, 0))
        self.desc_lbl = tk.Label(inner, text="Awaiting first batch…", bg=COLORS["card"],
                                  fg=COLORS["text_muted"], font=FONT_LABEL, wraplength=190, justify="left")
        self.desc_lbl.pack(anchor="w", pady=(2, 0))

    def set_value(self, pct, processed):
        if processed <= 0:
            self.grade_lbl.configure(text="—", fg=COLORS["text_muted"])
            self.desc_lbl.configure(text="Awaiting first batch…")
            return
        if pct >= 95:
            grade, color, desc = "A+", COLORS["success"], "Excellent match quality — engine performing optimally."
        elif pct >= 85:
            grade, color, desc = "A", COLORS["success"], "Strong match quality across this batch."
        elif pct >= 70:
            grade, color, desc = "B", COLORS["warn"], "Good, but several documents need a manual look."
        elif pct >= 50:
            grade, color, desc = "C", COLORS["warn"], "Moderate failure rate — check name/date formatting."
        else:
            grade, color, desc = "D", COLORS["error"], "High failure rate — review Excel data & scan quality."
        self.grade_lbl.configure(text=grade, fg=color)
        self.desc_lbl.configure(text=desc)


class InsightsCard(tk.Frame):
    """Plain-language summary lines computed from the live counters."""
    def __init__(self, parent, **kw):
        outer_bg = kw.pop("bg", None) or _bg_of(parent)
        super().__init__(parent, bg=outer_bg, **kw)
        shadow = tk.Frame(self, bg=COLORS["shadow"])
        shadow.pack(fill="both", expand=True)
        body = tk.Frame(shadow, bg=COLORS["card"], highlightthickness=1, highlightbackground=COLORS["border"])
        body.pack(fill="both", expand=True, padx=(0, 3), pady=(0, 3))
        inner = tk.Frame(body, bg=COLORS["card"], padx=16, pady=14)
        inner.pack(fill="both", expand=True)
        top = tk.Frame(inner, bg=COLORS["card"])
        top.pack(fill="x")
        tk.Label(top, text="✨", bg=COLORS["card"], font=("Segoe UI Emoji", 13)).pack(side="left")
        tk.Label(top, text="Smart Insights", bg=COLORS["card"], fg=COLORS["text_sec"],
                 font=FONT_BODY_S).pack(side="left", padx=(8, 0))
        self.lines_box = tk.Frame(inner, bg=COLORS["card"])
        self.lines_box.pack(fill="x", pady=(8, 0), anchor="w")
        self._line_labels = []

    def set_lines(self, lines):
        for lbl in self._line_labels:
            lbl.destroy()
        self._line_labels = []
        if not lines:
            lbl = tk.Label(self.lines_box, text="Run a batch to see live insights here.",
                            bg=COLORS["card"], fg=COLORS["text_muted"], font=FONT_LABEL,
                            justify="left", wraplength=230, anchor="w")
            lbl.pack(anchor="w", pady=2, fill="x")
            self._line_labels.append(lbl)
            return
        for text, color in lines:
            lbl = tk.Label(self.lines_box, text=text, bg=COLORS["card"], fg=color,
                            font=FONT_BODY_S, justify="left", wraplength=230, anchor="w")
            lbl.pack(anchor="w", pady=2, fill="x")
            self._line_labels.append(lbl)


class RecommendationPanel(tk.Frame):
    """A single highlighted, color-coded AI tip based on failure rate."""
    def __init__(self, parent, **kw):
        outer_bg = kw.pop("bg", None) or _bg_of(parent)
        super().__init__(parent, bg=outer_bg, **kw)
        self.body = tk.Frame(self, bg=COLORS["success_bg"], highlightthickness=1,
                              highlightbackground=COLORS["border_soft"])
        self.body.pack(fill="both", expand=True)
        self._inner = tk.Frame(self.body, bg=self.body.cget("bg"), padx=14, pady=12)
        self._inner.pack(fill="both", expand=True)
        self.icon_lbl = tk.Label(self._inner, text="✅", bg=self._inner.cget("bg"), font=("Segoe UI Emoji", 14))
        self.icon_lbl.pack(side="left", anchor="n")
        self.text_lbl = tk.Label(self._inner, text="Run a batch to get AI recommendations.",
                                  bg=self._inner.cget("bg"), fg=COLORS["text"], font=FONT_BODY_S,
                                  wraplength=220, justify="left", anchor="w")
        self.text_lbl.pack(side="left", padx=(10, 0), fill="x", expand=True)

    def set_message(self, icon, text, tone="success"):
        bg = {"success": COLORS["success_bg"], "warn": COLORS["warn_bg"],
              "error": COLORS["error_bg"]}.get(tone, COLORS["success_bg"])
        self.body.configure(bg=bg, highlightbackground=bg)
        self._inner.configure(bg=bg)
        self.icon_lbl.configure(text=icon, bg=bg)
        self.text_lbl.configure(text=text, bg=bg)


class LiveAnalyticsWidget(tk.Frame):
    """Rolling sparkline of matched vs failed counts over the batch."""
    def __init__(self, parent, width=240, height=64, **kw):
        outer_bg = kw.pop("bg", None) or _bg_of(parent)
        super().__init__(parent, bg=outer_bg, **kw)
        shadow = tk.Frame(self, bg=COLORS["shadow"])
        shadow.pack(fill="both", expand=True)
        body = tk.Frame(shadow, bg=COLORS["card"], highlightthickness=1, highlightbackground=COLORS["border"])
        body.pack(fill="both", expand=True, padx=(0, 3), pady=(0, 3))
        inner = tk.Frame(body, bg=COLORS["card"], padx=16, pady=14)
        inner.pack(fill="both", expand=True)
        top = tk.Frame(inner, bg=COLORS["card"])
        top.pack(fill="x")
        tk.Label(top, text="📈", bg=COLORS["card"], font=("Segoe UI Emoji", 13)).pack(side="left")
        tk.Label(top, text="Live Analytics", bg=COLORS["card"], fg=COLORS["text_sec"],
                 font=FONT_BODY_S).pack(side="left", padx=(8, 0))
        legend = tk.Frame(top, bg=COLORS["card"])
        legend.pack(side="right")
        for color, name in [(COLORS["success"], "Matched"), (COLORS["error"], "Failed")]:
            dotc = tk.Canvas(legend, width=8, height=8, bg=COLORS["card"], highlightthickness=0)
            dotc.create_oval(0, 0, 8, 8, fill=color, outline="")
            dotc.pack(side="left", padx=(8, 2))
            tk.Label(legend, text=name, bg=COLORS["card"], fg=COLORS["text_muted"], font=FONT_LABEL).pack(side="left")
        self.canvas = tk.Canvas(inner, width=width, height=height, bg=COLORS["card"], highlightthickness=0)
        self.canvas.pack(fill="x", pady=(8, 0))
        self._success_hist = []
        self._failed_hist = []
        self._w, self._h = width, height

    def push(self, success, failed):
        self._success_hist.append(success)
        self._failed_hist.append(failed)
        if len(self._success_hist) > 40:
            self._success_hist.pop(0)
            self._failed_hist.pop(0)
        self._redraw()

    def reset(self):
        self._success_hist = []
        self._failed_hist = []
        self._redraw()

    def _redraw(self):
        c = self.canvas
        c.delete("all")
        w, h = self._w, self._h
        pts_s, pts_f = self._success_hist, self._failed_hist
        if len(pts_s) < 2:
            c.create_text(w / 2, h / 2, text="Waiting for batch data…", fill=COLORS["text_muted"], font=FONT_LABEL)
            return
        hi = max(max(pts_s), max(pts_f), 1)
        step = w / (len(pts_s) - 1)

        def draw_line(points, color):
            coords = []
            for i, v in enumerate(points):
                x = i * step
                y = h - 4 - (v / hi) * (h - 8)
                coords.extend([x, y])
            if len(coords) >= 4:
                c.create_line(*coords, fill=color, width=2, smooth=True, capstyle="round")

        draw_line(pts_f, COLORS["error"])
        draw_line(pts_s, COLORS["success"])
        # Add a subtle baseline
        c.create_line(0, h-2, w, h-2, fill=COLORS["border_soft"], width=1)


# ─────────────────────────────────────────────────────────────────────
# MAIN APPLICATION — DOCVERIFY PRO
# ─────────────────────────────────────────────────────────────────────
class DocVerifyApp:
    def __init__(self, root):
        self.root = root
        self.root.title(f"{APP_NAME} — {APP_TAGLINE}")
        self.root.geometry("1400x900")
        self.root.minsize(1200, 780)
        self.root.configure(bg=COLORS["bg"])

        if CTK_AVAILABLE:
            ctk.set_appearance_mode("light")
            ctk.set_default_color_theme("blue")

        self.log_queue = queue.Queue()
        self.progress_queue = queue.Queue()
        self.process_thread = None
        self.is_running = False

        self.excel_path = tk.StringVar()
        self.pdf_folder = tk.StringVar()
        self.success_folder = tk.StringVar()
        self.failed_folder = tk.StringVar()
        self.status_text = tk.StringVar(value="Ready")
        self.search_var = tk.StringVar()
        self._selected_preview_file = None

        self._stat_cards = {}
        self._insights_card = None
        self._health_card = None
        self._recommendation = None
        self._analytics = None
        self._ai_status = None

        self._build_layout()
        self._show_page("verify")
        self.root.after(200, self._poll_queues)
        SplashScreen(self.root)

    # ─── Layout ──────────────────────────────────────────────────────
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
        bar = tk.Frame(self.root, bg=COLORS["card"], height=56, highlightthickness=1,
                       highlightbackground=COLORS["border"])
        bar.pack(fill="x", side="top")
        bar.pack_propagate(False)

        logo_frame = tk.Frame(bar, bg=COLORS["card"])
        logo_frame.pack(side="left", fill="y", padx=16)
        tk.Label(logo_frame, text="⬡", bg=COLORS["card"], fg=COLORS["primary"],
                 font=("Segoe UI Emoji", 22)).pack(side="left", padx=(0, 8), pady=12)
        tk.Label(logo_frame, text=APP_NAME, bg=COLORS["card"], fg=COLORS["text"],
                 font=("Segoe UI Semibold", 14)).pack(side="left")

        right = tk.Frame(bar, bg=COLORS["card"])
        right.pack(side="right", padx=16, fill="y")
        self._ai_status = AIStatusPill(right, bg=COLORS["card"])
        self._ai_status.pack(side="left", padx=(0, 16), pady=12)
        tk.Label(right, text=f"v{APP_VERSION}", bg=COLORS["card"],
                 fg=COLORS["text_muted"], font=("Segoe UI", 8)).pack(side="left", padx=(0, 8))

    def _build_sidebar(self, parent):
        sidebar = tk.Frame(parent, bg=COLORS["sidebar"], width=220, highlightthickness=1,
                           highlightbackground=COLORS["border"])
        sidebar.pack(side="left", fill="y")
        sidebar.pack_propagate(False)

        self._sidebar_items = {}
        nav_items = [
            ("verify", "Verification", "📋"),
            ("search", "Search Records", "🔍"),
            ("settings", "Settings", "⚙"),
        ]
        for key, label, icon in nav_items:
            item = SidebarItem(sidebar, label, icon,
                               command=lambda k=key: self._show_page(k))
            item.pack(fill="x", pady=1)
            self._sidebar_items[key] = item

        footer = tk.Frame(sidebar, bg=COLORS["sidebar"])
        footer.pack(side="bottom", fill="x", pady=12, padx=12)
        tk.Frame(footer, bg=COLORS["border_soft"], height=1).pack(fill="x", pady=(0, 8))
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

    # ─── Verify Page ──────────────────────────────────────────────
    def _build_verify_page(self):
        page = tk.Frame(self.content, bg=COLORS["bg"])
        self.pages["verify"] = page

        # Header row
        header = tk.Frame(page, bg=COLORS["bg"])
        header.pack(fill="x", pady=(0, PAD))
        tk.Label(header, text="Verification Dashboard", bg=COLORS["bg"],
                 fg=COLORS["text"], font=FONT_HERO).pack(side="left")
        tk.Label(header, text="AI‑powered batch verification engine",
                 bg=COLORS["bg"], fg=COLORS["text_sec"], font=FONT_BODY).pack(side="left", padx=(12, 0), anchor="s", pady=(0, 5))

        # Stats row with chips
        stats_row = tk.Frame(page, bg=COLORS["bg"])
        stats_row.pack(fill="x", pady=(0, PAD))
        stat_defs = [
            ("processed", "Processed", COLORS["accent"], "📁"),
            ("success", "Matched", COLORS["success"], "✓"),
            ("failed", "Failed", COLORS["error"], "✗"),
            ("remaining", "Remaining", COLORS["warn"], "⏳"),
        ]
        for key, lbl, color, icon in stat_defs:
            card = StatChip(stats_row, lbl, color, icon)
            card.pack(side="left", fill="x", expand=True, padx=(0, 8))
            self._stat_cards[key] = card

        # Main two-column layout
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

        # Add the new AI insight widgets to the right panel (below preview)
        # We'll place them inside a separate panel at the bottom of the right column
        insights_panel = tk.Frame(right, bg=COLORS["bg"])
        insights_panel.pack(fill="both", expand=True, pady=(PAD, 0))
        insights_panel.columnconfigure(0, weight=1)
        insights_panel.columnconfigure(1, weight=1)
        insights_panel.rowconfigure(0, weight=1)
        insights_panel.rowconfigure(1, weight=1)

        # Health score (top-left)
        self._health_card = HealthScoreCard(insights_panel)
        self._health_card.grid(row=0, column=0, sticky="nsew", padx=(0, 8), pady=(0, 8))

        # Confidence gauge (top-right)
        self._gauge = ConfidenceGauge(insights_panel, size=100, thickness=10, color=COLORS["primary"])
        self._gauge.grid(row=0, column=1, sticky="nsew", padx=(8, 0), pady=(0, 8))

        # Recommendations (bottom-left)
        self._recommendation = RecommendationPanel(insights_panel)
        self._recommendation.grid(row=1, column=0, sticky="nsew", padx=(0, 8), pady=(8, 0))

        # Smart Insights (bottom-right)
        self._insights_card = InsightsCard(insights_panel)
        self._insights_card.grid(row=1, column=1, sticky="nsew", padx=(8, 0), pady=(8, 0))

    def _build_file_config(self, parent):
        panel = Panel(parent, "Configuration", icon="⚙", subtitle="Set up paths and start verification")
        panel.pack(fill="x", pady=(0, PAD))
        body = panel.content()
        body.configure(bg=COLORS["card"])

        # Path fields
        rows = [
            ("Excel Database", self.excel_path, self.browse_excel),
            ("PDF Source", self.pdf_folder, self.browse_pdf),
            ("Success Output", self.success_folder, self.browse_success),
            ("Failed Output", self.failed_folder, self.browse_failed),
        ]
        for label, var, cmd in rows:
            field = FloatingPathField(body, label, var, cmd, validate_fn=lambda p: bool(p) and os.path.exists(p))
            field.pack(fill="x", pady=(0, 6))

        # Buttons
        btn_row = tk.Frame(body, bg=COLORS["card"])
        btn_row.pack(fill="x", pady=(12, 0))
        self._start_btn = GradientButton(btn_row, "▶  Start Verification", command=self.start_processing,
                                         width=200, height=42, icon="🚀")
        self._start_btn.pack(side="left")
        self._stop_btn = GradientButton(btn_row, "■  Stop", command=self.stop_processing,
                                        width=120, height=42, color_top=COLORS["error"],
                                        color_bottom=COLORS["error_dark"], icon="⏹")
        self._stop_btn.pack(side="left", padx=(10, 0))

    def _build_progress_section(self, parent):
        panel = Panel(parent, "Progress", icon="📊", subtitle="Live batch progress")
        panel.pack(fill="x", pady=(0, PAD))
        body = panel.content()
        body.configure(bg=COLORS["card"])

        # Progress bar with custom styling
        pb_outer = tk.Frame(body, bg=COLORS["border_soft"], height=8, highlightthickness=0)
        pb_outer.pack(fill="x", pady=(0, 8))
        self._progress_inner = tk.Frame(pb_outer, bg=COLORS["primary"], height=8, width=0)
        self._progress_inner.place(x=0, y=0, height=8)
        self._pb_container = pb_outer

        pct_row = tk.Frame(body, bg=COLORS["card"])
        pct_row.pack(fill="x")
        self._pct_lbl = tk.Label(pct_row, text="0%", bg=COLORS["card"],
                                 fg=COLORS["primary"], font=FONT_STAT)
        self._pct_lbl.pack(side="left")
        self._cur_file_lbl = tk.Label(pct_row, text="No file being processed",
                                      bg=COLORS["card"], fg=COLORS["text_sec"],
                                      font=FONT_BODY, wraplength=280, justify="left")
        self._cur_file_lbl.pack(side="left", padx=(12, 0), anchor="s", pady=(0, 4))

    def _build_console_section(self, parent):
        panel = Panel(parent, "Activity Stream", icon="💻", subtitle="AI parsing & verification log")
        panel.pack(fill="both", expand=True)
        body = panel.content()
        body.configure(bg=COLORS["card"], padx=0, pady=0)
        self.console = TerminalConsole(body)
        self.console.pack(fill="both", expand=True, padx=0, pady=0)

    def _build_preview_section(self, parent):
        panel = Panel(parent, "PDF Preview", icon="🗒", subtitle="Preview matched or failed documents")
        panel.pack(fill="both", expand=True)
        body = panel.content()
        body.configure(bg=COLORS["card"])

        ctrl = tk.Frame(body, bg=COLORS["card"])
        ctrl.pack(fill="x", padx=PAD, pady=(6, 0))
        for text, cmd, color in [
            ("Refresh Lists", self.refresh_preview_lists, COLORS["primary"]),
            ("Preview Selected", self.preview_selected_pdf, COLORS["secondary"]),
            ("Open Output", self.open_output_folder, COLORS["accent"]),
        ]:
            btn = SoftButton(ctrl, text, cmd, width=130, height=32,
                             color=lighten(color, 0.90), text_color=color, font=FONT_BODY_S)
            btn.pack(side="left", padx=2)

        content = tk.Frame(body, bg=COLORS["card"])
        content.pack(fill="both", expand=True, padx=PAD, pady=PAD)
        content.columnconfigure(0, weight=1)
        content.columnconfigure(1, weight=1)

        # Lists
        left_panel = tk.Frame(content, bg=COLORS["card"])
        left_panel.grid(row=0, column=0, sticky="nsew", padx=(0, 8), pady=4)
        tk.Label(left_panel, text="Matched PDFs", bg=COLORS["card"],
                 fg=COLORS["text"], font=FONT_BOLD).pack(anchor="w")
        self._success_list = tk.Listbox(
            left_panel, bg=COLORS["card_alt"], fg=COLORS["text"],
            selectbackground=COLORS["primary_light"], bd=1, relief="flat", activestyle="none",
            font=FONT_BODY_S, highlightthickness=1, highlightbackground=COLORS["border"])
        self._success_list.pack(fill="both", expand=True, pady=(4, 0))
        self._success_list.bind("<<ListboxSelect>>", lambda e: self._on_preview_select("success"))

        right_panel = tk.Frame(content, bg=COLORS["card"])
        right_panel.grid(row=0, column=1, sticky="nsew", padx=(8, 0), pady=4)
        tk.Label(right_panel, text="Failed PDFs", bg=COLORS["card"],
                 fg=COLORS["text"], font=FONT_BOLD).pack(anchor="w")
        self._failed_list = tk.Listbox(
            right_panel, bg=COLORS["card_alt"], fg=COLORS["text"],
            selectbackground=COLORS["primary_light"], bd=1, relief="flat", activestyle="none",
            font=FONT_BODY_S, highlightthickness=1, highlightbackground=COLORS["border"])
        self._failed_list.pack(fill="both", expand=True, pady=(4, 0))
        self._failed_list.bind("<<ListboxSelect>>", lambda e: self._on_preview_select("failed"))

        # Preview label
        self.preview_canvas = tk.Label(
            body,
            text="Select a PDF to preview",
            bg=COLORS["card_alt"], fg=COLORS["text_sec"],
            font=FONT_BODY, anchor="center", padx=10, pady=10
        )
        self.preview_canvas.pack(fill="both", expand=True, padx=PAD, pady=(0, PAD))

    # ─── Search Page ──────────────────────────────────────────────
    def _build_search_page(self):
        page = tk.Frame(self.content, bg=COLORS["bg"])
        self.pages["search"] = page

        header = tk.Frame(page, bg=COLORS["bg"])
        header.pack(fill="x", pady=(0, PAD))
        tk.Label(header, text="Search Records", bg=COLORS["bg"],
                 fg=COLORS["text"], font=FONT_HERO).pack(side="left")

        panel = Panel(page, icon="🔍")
        panel.pack(fill="both", expand=True)
        body = panel.content()
        body.configure(bg=COLORS["card"])

        search_row = tk.Frame(body, bg=COLORS["card"])
        search_row.pack(fill="x", padx=PAD, pady=(6, 0))
        entry = tk.Entry(search_row, textvariable=self.search_var,
                         bg=COLORS["card_alt"], fg=COLORS["text"],
                         insertbackground=COLORS["primary"], relief="flat",
                         font=FONT_LARGE, bd=1, highlightthickness=1,
                         highlightbackground=COLORS["border"])
        entry.pack(side="left", fill="x", expand=True, ipady=9, ipadx=10)
        entry.bind("<Return>", lambda e: self.search_records())
        btn = GradientButton(search_row, "Search", self.search_records,
                             width=110, height=38, icon="🔍")
        btn.pack(side="left", padx=(8, 0))

        tk.Label(body, text="Search by Code, Name, or Aadhaar Number",
                 bg=COLORS["card"], fg=COLORS["text_muted"],
                 font=FONT_BODY_S).pack(anchor="w", padx=PAD, pady=(8, 4))
        tk.Frame(body, bg=COLORS["border_soft"], height=1).pack(fill="x", padx=PAD)

        self.search_results = tk.Text(
            body, height=26, wrap="word",
            bg=COLORS["card_alt"], fg=COLORS["text"],
            insertbackground=COLORS["primary"],
            font=("Consolas", 10), bd=0, relief="flat",
            selectbackground=COLORS["primary_light"],
            state="disabled",
        )
        self.search_results.pack(fill="both", expand=True, padx=PAD, pady=(8, PAD))
        self.search_results.tag_configure("header", foreground=COLORS["primary"],
                                          font=("Consolas", 10, "bold"))
        self.search_results.tag_configure("ok", foreground=COLORS["success"])
        self.search_results.tag_configure("fail", foreground=COLORS["error"])
        self.search_results.tag_configure("muted", foreground=COLORS["text_sec"])
        self.search_results.tag_configure("sep", foreground=COLORS["border"])

    # ─── Settings Page ─────────────────────────────────────────────
    def _build_settings_page(self):
        page = tk.Frame(self.content, bg=COLORS["bg"])
        self.pages["settings"] = page

        header = tk.Frame(page, bg=COLORS["bg"])
        header.pack(fill="x", pady=(0, PAD))
        tk.Label(header, text="Settings", bg=COLORS["bg"],
                 fg=COLORS["text"], font=FONT_HERO).pack(side="left")

        panel = Panel(page, "OCR & Engine Configuration", icon="🛠")
        panel.pack(fill="x", pady=(0, PAD))
        body = panel.content()
        body.configure(bg=COLORS["card"])

        grid = tk.Frame(body, bg=COLORS["card"], padx=PAD)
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
            entry = tk.Entry(grid, textvariable=v, bg=COLORS["card_alt"],
                             fg=COLORS["text"], insertbackground=COLORS["primary"],
                             relief="flat", font=FONT_BODY, bd=1,
                             highlightthickness=1, highlightbackground=COLORS["border"])
            entry.grid(row=i, column=1, sticky="ew", padx=(12, 0), ipady=6)

        btn = GradientButton(body, "Apply Settings", self._apply_settings,
                             width=160, height=36, icon="✓")
        btn.pack(anchor="w", padx=PAD, pady=(0, PAD))

        about = Panel(page, "About", icon="ℹ")
        about.pack(fill="x")
        abody = about.content()
        abody.configure(bg=COLORS["card"])
        info = [
            (APP_NAME, APP_TAGLINE),
            ("Version", APP_VERSION),
            ("Framework", "CustomTkinter + Tkinter"),
            ("OCR", "Tesseract + pdfplumber"),
        ]
        for k, v in info:
            row = tk.Frame(abody, bg=COLORS["card"])
            row.pack(fill="x", padx=PAD, pady=2)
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
            self._ai_status.set_state(True)
            self._start_btn.set_loading(True)
        else:
            self.status_text.set("Ready")
            self._ai_status.set_state(False)
            self._start_btn.set_loading(False)

    def _update_progress(self, processed, total, success, failed):
        pct = int((processed / total) * 100) if total else 0
        self._pct_lbl.configure(text=f"{pct}%")
        self.root.update_idletasks()
        full = self._pb_container.winfo_width()
        self._progress_inner.place(x=0, y=0, width=int(full*(pct/100)), height=8)

        for key, val in [("processed", processed), ("success", success),
                         ("failed", failed), ("remaining", max(0, total-processed))]:
            self._stat_cards[key].set_value(val)

        # Update AI widgets
        total_done = processed
        if total_done > 0:
            success_rate = (success / total_done) * 100
            self._gauge.set_value(success_rate)
            self._health_card.set_value(success_rate, total_done)
            # Insights
            lines = []
            if success > 0:
                lines.append((f"✓ {success} matched successfully", COLORS["success"]))
            if failed > 0:
                lines.append((f"✗ {failed} failed", COLORS["error"]))
            if scan_issues := getattr(self, '_scan_issues', 0):
                lines.append((f"⚠ {scan_issues} scan issues detected", COLORS["warn"]))
            if not lines:
                lines.append(("⏳ Processing in progress…", COLORS["text_sec"]))
            self._insights_card.set_lines(lines)
            # Recommendation
            if failed > 0 and success > 0:
                if success_rate > 80:
                    self._recommendation.set_message("✅", "Strong match rate. Consider checking the failed files for OCR issues.", "success")
                elif success_rate > 50:
                    self._recommendation.set_message("⚠️", "Moderate match rate. Review name/date extraction rules.", "warn")
                else:
                    self._recommendation.set_message("❌", "High failure rate. Check Excel data format and scan quality.", "error")
            elif failed > 0:
                self._recommendation.set_message("❌", "All files failed. Verify your Excel data and OCR settings.", "error")
            else:
                self._recommendation.set_message("✅", "All files matched perfectly! Great data quality.", "success")

        if processed == total and total > 0:
            # Analytics sparkline update – we'll keep it simple: push last point
            if hasattr(self, '_analytics') and self._analytics:
                self._analytics.push(success, failed)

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
            sr.configure(state)="disabled"  
            return