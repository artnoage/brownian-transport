# /// script
# requires-python = ">=3.11"
# dependencies = ["reportlab==5.1.3", "pypdf==7.4.2"]
# ///
"""Run with uv run build.py from this directory. Requires a TeX Live installation."""
from io import BytesIO
from pathlib import Path
import subprocess
from pypdf import PdfReader, PdfWriter
from reportlab.lib.colors import HexColor
from reportlab.pdfgen import canvas

base = Path(__file__).resolve().parent
out = base
build = base / "temp" / "pdfs"
build.mkdir(parents=True, exist_ok=True)
out.mkdir(parents=True, exist_ok=True)
subprocess.run(["latexmk", "-pdf", "-interaction=nonstopmode", "-halt-on-error",
                "-outdir=temp/pdfs", "brownian-transport.tex"], cwd=base, check=True)
reader = PdfReader(build / "brownian-transport.pdf")
pdf = PdfWriter(clone_from=reader)
n = len(reader.pages)
assert n == 9, f"Inspect the TeX layout before producing {n} pages"
for i, page in enumerate(pdf.pages, start=1):
    w, h = float(page.mediabox.width), float(page.mediabox.height)
    stream = BytesIO()
    c = canvas.Canvas(stream, pagesize=(w, h))
    x0 = 26 * 72 / 25.4
    x1 = w - x0
    c.setFillColor(HexColor("#006862"))
    c.setFont("Helvetica-Bold", 8.5)
    c.drawString(x0, h-41, "PROBABILITY   /   OPTIMAL TRANSPORT")
    c.setFillColor(HexColor("#304960"))
    c.setFont("Helvetica", 8.5)
    c.drawRightString(x1, h-41, "PROOF GUIDE     /     20 DEC 2026")
    c.setStrokeColor(HexColor("#C4D4D3"))
    c.setLineWidth(.55)
    c.line(x0, h-50, x1, h-50)
    c.line(x0, 49, x1, 49)
    c.setFillColor(HexColor("#304960"))
    c.setFont("Helvetica", 8.5)
    label = "Brownian transport     /     A guide to the Lean proof"
    c.drawString(x0, 34, label)
    c.setFont("Helvetica-Bold", 8.5)
    c.drawRightString(x1, 34, f"{i:02}   /   {n:02}")
    c.showPage()
    c.save()
    page.merge_page(PdfReader(BytesIO(stream.getvalue())).pages[0])
pdf.add_metadata({"/Title": "Brownian transport on the ball and the flat torus",
                  "/Subject": "A guide to the Lean proof of problem 2307.10325",
                  "/Author": "Codex with Gemini and Hermes"})
target = out / "brownian-transport.pdf"
pdf.write(target)
final = PdfReader(target)
assert len(final.pages)==9
for i, page in enumerate(final.pages, start=1):
    body = page.extract_text()
    assert len(body) > 1300 and "??" not in body, (i,len(body))
print("Verified", target, target.stat().st_size, "bytes")
