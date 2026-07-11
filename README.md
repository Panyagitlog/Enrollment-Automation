# Enrollment Auto Verification

A professional Python desktop application for automating bulk PDF verification against Excel data.

## Features
- Modern dark/light UI with CustomTkinter fallback to Tkinter
- Select Excel file, PDF folder, success folder, failed folder
- Live logs and progress bar
- Success / failed counts and estimated remaining files
- Text and scanned PDF support via `pdfplumber` and `pytesseract`
- Fuzzy student name matching
- Code, Aadhaar, and date validation
- Duplicate PDF detection and auto-rename
- PDF preview support
- Search Excel records
- Export verification report and failed report separately
- Multi-threaded processing
- Resume-support via matched status in Excel output
- Ready for PyInstaller conversion

## Requirements
- Python 3.9+ recommended
- `Tesseract OCR`
- `Poppler` for `pdf2image`

## Python dependencies
```bash
pip install pandas openpyxl pdfplumber pytesseract pdf2image pillow customtkinter rapidfuzz
```

Optional dependencies:
```bash
pip install tkinterdnd2
```

## Tesseract OCR Setup
1. Install Tesseract from: https://github.com/tesseract-ocr/tesseract
2. Default Windows install path is usually `C:\Program Files\Tesseract-OCR\tesseract.exe`
3. Update `TESSERACT_CMD` in `Autoenroll.py` if your installation path differs.

## Poppler Setup
1. Install Poppler for Windows from: https://poppler.freedesktop.org/
2. Extract and note the `bin` folder path.
3. Update `POPPLER_PATH` in `Autoenroll.py` if needed.

## Running the application
```bash
python Autoenroll.py
```

## Building an EXE with PyInstaller
```bash
pip install pyinstaller
pyinstaller --noconfirm --onefile --windowed Autoenroll.py
```

If using `customtkinter`, include additional packages as needed.

## Notes
- If `customtkinter` is not installed, the app still runs with standard Tkinter styles.
- The Excel file must contain these columns:
  - `Code`
  - `Student Name`
  - `Aadhaar Number`
  - `Course Start Date`
  - `Course End Date`
- Output reports are saved alongside the Excel file.
