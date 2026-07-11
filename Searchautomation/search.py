# =========================================================
# PDF AUTO SORTER GUI - FINAL FULL WORKING CODE
# =========================================================
#
# FEATURES:
# ✔ Select OLD PDF Folder
# ✔ Select NEW SAVE Folder
# ✔ Select Excel File
# ✔ Auto Detect Excel Columns
# ✔ Auto Create Company Folders
# ✔ Copy PDFs Automatically
# ✔ Remove Invalid Folder Characters
# ✔ Live Output Console
# ✔ Handles Extra Spaces
# ✔ Beginner Friendly
#
# =========================================================
# INSTALL:
#
# pip install pandas openpyxl
#
# =========================================================
# RUN:
#
# python pdf_sorter_gui.py
#
# =========================================================

import os
import shutil
import threading
import pandas as pd
import tkinter as tk
from tkinter import filedialog, messagebox, scrolledtext

# =========================================================
# MAIN WINDOW
# =========================================================

root = tk.Tk()
root.title("PDF Auto Sorter")
root.geometry("900x700")
root.configure(bg="#111111")

# =========================================================
# VARIABLES
# =========================================================

old_folder_var = tk.StringVar()
new_folder_var = tk.StringVar()
excel_file_var = tk.StringVar()

# =========================================================
# BROWSE FUNCTIONS
# =========================================================

def browse_old_folder():
    folder = filedialog.askdirectory()
    if folder:
        old_folder_var.set(folder)

def browse_new_folder():
    folder = filedialog.askdirectory()
    if folder:
        new_folder_var.set(folder)

def browse_excel():
    file = filedialog.askopenfilename(
        filetypes=[("Excel Files", "*.xlsx *.xls")]
    )

    if file:
        excel_file_var.set(file)

# =========================================================
# LOG FUNCTION
# =========================================================

def log(message):

    output_box.insert(tk.END, message + "\n")
    output_box.see(tk.END)

    root.update()

# =========================================================
# START PROCESS
# =========================================================

def start_process():

    old_folder = old_folder_var.get().strip()
    new_folder = new_folder_var.get().strip()
    excel_file = excel_file_var.get().strip()

    if not old_folder:
        messagebox.showerror(
            "Error",
            "Select OLD PDF Folder"
        )
        return

    if not new_folder:
        messagebox.showerror(
            "Error",
            "Select NEW SAVE Folder"
        )
        return

    if not excel_file:
        messagebox.showerror(
            "Error",
            "Select Excel File"
        )
        return

    process_button.config(state="disabled")

    threading.Thread(
        target=process_files,
        args=(old_folder, new_folder, excel_file),
        daemon=True
    ).start()

# =========================================================
# MAIN PROCESS
# =========================================================

def process_files(old_folder, new_folder, excel_file):

    try:

        output_box.delete(1.0, tk.END)

        log("====================================")
        log("      PDF AUTO SORTER STARTED")
        log("====================================")
        log("")

        # =================================================
        # LOAD EXCEL
        # =================================================

        log("Loading Excel File...")

        df = pd.read_excel(excel_file)

        # =================================================
        # CLEAN COLUMN NAMES
        # =================================================

        df.columns = df.columns.str.strip()

        # =================================================
        # AUTO DETECT COLUMNS
        # =================================================

        CODE_COLUMN = df.columns[0]
        COMPANY_COLUMN = df.columns[1]

        # =================================================
        # CLEAN DATA
        # =================================================

        df[CODE_COLUMN] = (
            df[CODE_COLUMN]
            .astype(str)
            .str.strip()
        )

        df[COMPANY_COLUMN] = (
            df[COMPANY_COLUMN]
            .astype(str)
            .str.strip()
        )

        log("Excel Loaded Successfully")
        log(f"Code Column    : {CODE_COLUMN}")
        log(f"Company Column : {COMPANY_COLUMN}")
        log("")

        # =================================================
        # CREATE OUTPUT FOLDER
        # =================================================

        os.makedirs(new_folder, exist_ok=True)

        # =================================================
        # GET PDF FILES
        # =================================================

        pdf_files = [
            file for file in os.listdir(old_folder)
            if file.lower().endswith(".pdf")
        ]

        total = len(pdf_files)

        matched = 0
        not_matched = 0

        log(f"Total PDFs Found : {total}")
        log("")

        # =================================================
        # PROCESS EACH PDF
        # =================================================

        for index, file in enumerate(pdf_files, start=1):

            # =============================================
            # REMOVE .pdf
            # =============================================

            pdf_name = os.path.splitext(file)[0]

            # =============================================
            # CLEAN PDF NAME
            # =============================================

            pdf_name = pdf_name.strip()

            # =============================================
            # FIND MATCH
            # =============================================

            result = df[
                df[CODE_COLUMN] == pdf_name
            ]

            # =============================================
            # MATCH FOUND
            # =============================================

            if not result.empty:

                company_name = str(
                    result.iloc[0][COMPANY_COLUMN]
                ).strip()

                # =========================================
                # REMOVE INVALID FOLDER CHARACTERS
                # =========================================

                invalid_chars = r'<>:"/\|?*'

                for char in invalid_chars:
                    company_name = company_name.replace(char, "_")

                # =========================================
                # CREATE COMPANY FOLDER
                # =========================================

                company_folder = os.path.join(
                    new_folder,
                    company_name
                )

                os.makedirs(
                    company_folder,
                    exist_ok=True
                )

                # =========================================
                # SOURCE FILE
                # =========================================

                source_file = os.path.join(
                    old_folder,
                    file
                )

                # =========================================
                # DESTINATION FILE
                # =========================================

                destination_file = os.path.join(
                    company_folder,
                    file
                )

                # =========================================
                # COPY PDF
                # =========================================

                shutil.copy2(
                    source_file,
                    destination_file
                )

                matched += 1

                log(
                    f"[{index}/{total}] "
                    f"MATCHED  →  "
                    f"{file}  →  {company_name}"
                )

            # =============================================
            # NOT MATCHED
            # =============================================

            else:

                not_matched += 1

                log(
                    f"[{index}/{total}] "
                    f"NOT MATCHED  →  "
                    f"{file}"
                )

        # =================================================
        # FINAL REPORT
        # =================================================

        log("")
        log("====================================")
        log("         PROCESS COMPLETED")
        log("====================================")
        log(f"Matched PDFs     : {matched}")
        log(f"Not Matched PDFs : {not_matched}")
        log("")
        log("OUTPUT LOCATION:")
        log(new_folder)

        messagebox.showinfo(
            "Completed",
            "PDF Sorting Completed Successfully"
        )

    except Exception as e:

        messagebox.showerror(
            "Error",
            str(e)
        )

    finally:

        process_button.config(state="normal")

# =========================================================
# TITLE
# =========================================================

title = tk.Label(
    root,
    text="PDF AUTO SORTER",
    font=("Arial", 24, "bold"),
    fg="white",
    bg="#111111"
)

title.pack(pady=20)

# =========================================================
# OLD PDF FOLDER
# =========================================================

frame1 = tk.Frame(root, bg="#111111")
frame1.pack(fill="x", padx=20, pady=10)

tk.Label(
    frame1,
    text="OLD PDF Folder",
    font=("Arial", 11, "bold"),
    fg="white",
    bg="#111111"
).pack(anchor="w")

tk.Entry(
    frame1,
    textvariable=old_folder_var,
    font=("Arial", 11),
    width=85
).pack(side="left", padx=(0, 10), pady=5)

tk.Button(
    frame1,
    text="Browse",
    command=browse_old_folder,
    bg="#ff4444",
    fg="white",
    font=("Arial", 10, "bold"),
    width=10
).pack(side="left")

# =========================================================
# NEW SAVE FOLDER
# =========================================================

frame2 = tk.Frame(root, bg="#111111")
frame2.pack(fill="x", padx=20, pady=10)

tk.Label(
    frame2,
    text="NEW SAVE Folder",
    font=("Arial", 11, "bold"),
    fg="white",
    bg="#111111"
).pack(anchor="w")

tk.Entry(
    frame2,
    textvariable=new_folder_var,
    font=("Arial", 11),
    width=85
).pack(side="left", padx=(0, 10), pady=5)

tk.Button(
    frame2,
    text="Browse",
    command=browse_new_folder,
    bg="#ff4444",
    fg="white",
    font=("Arial", 10, "bold"),
    width=10
).pack(side="left")

# =========================================================
# EXCEL FILE
# =========================================================

frame3 = tk.Frame(root, bg="#111111")
frame3.pack(fill="x", padx=20, pady=10)

tk.Label(
    frame3,
    text="Excel File",
    font=("Arial", 11, "bold"),
    fg="white",
    bg="#111111"
).pack(anchor="w")

tk.Entry(
    frame3,
    textvariable=excel_file_var,
    font=("Arial", 11),
    width=85
).pack(side="left", padx=(0, 10), pady=5)

tk.Button(
    frame3,
    text="Browse",
    command=browse_excel,
    bg="#ff4444",
    fg="white",
    font=("Arial", 10, "bold"),
    width=10
).pack(side="left")

# =========================================================
# START BUTTON
# =========================================================

process_button = tk.Button(
    root,
    text="START PROCESS",
    command=start_process,
    font=("Arial", 16, "bold"),
    bg="#00bb44",
    fg="white",
    padx=20,
    pady=12
)

process_button.pack(pady=20)

# =========================================================
# OUTPUT BOX
# =========================================================

output_box = scrolledtext.ScrolledText(
    root,
    height=22,
    font=("Consolas", 10),
    bg="#1e1e1e",
    fg="#00ff99",
    insertbackground="white"
)

output_box.pack(
    fill="both",
    expand=True,
    padx=20,
    pady=10
)

# =========================================================
# FOOTER
# =========================================================

footer = tk.Label(
    root,
    text="PDF Auto Sorting System",
    font=("Arial", 9),
    fg="gray",
    bg="#111111"
)

footer.pack(pady=5)

# =========================================================
# START GUI
# =========================================================

root.mainloop()