"""Render actual first-page previews of the published research PDFs."""
from pathlib import Path
import io
import subprocess
from PIL import Image, ImageDraw, ImageFilter, ImageOps

ROOT = Path(__file__).resolve().parents[1]
DEST = ROOT / "assets" / "papers"
PALETTES = {
    "light": ("#edf1f5", "#c7ced8", 50),
    "dark": ("#161d26", "#465462", 100),
}

def card(page, bg, border, opacity):
    w, h = 1250, 1580
    canvas = Image.new("RGBA", (w, h), bg)
    ImageDraw.Draw(canvas).rounded_rectangle(
        (1, 1, w-2, h-2), radius=24, outline=border, width=2
    )
    page = ImageOps.contain(page, (1050, 1390), Image.Resampling.LANCZOS)
    x, y = (w-page.width)//2, (h-page.height)//2
    shadow = Image.new("RGBA", (w,h))
    ImageDraw.Draw(shadow).rounded_rectangle(
        (x, y+13, x+page.width-1, y+page.height+12),
        radius=8, fill=(0,0,0,opacity)
    )
    canvas.alpha_composite(shadow.filter(ImageFilter.GaussianBlur(20)))
    mask = Image.new("L", page.size)
    ImageDraw.Draw(mask).rounded_rectangle(
        (0,0,page.width-1,page.height-1), radius=7, fill=255
    )
    canvas.paste(page, (x,y), mask)
    ImageDraw.Draw(canvas).rounded_rectangle(
        (x,y,x+page.width-1,y+page.height-1), radius=7, outline="#c7cdd1", width=1
    )
    return canvas.convert("RGB")

def main():
    DEST.mkdir(parents=True, exist_ok=True)
    for pdf in sorted(ROOT.glob("preprints/*/paper.pdf")):
        png = subprocess.check_output([
            "pdftoppm", "-f", "1", "-l", "1", "-singlefile", "-r", "180", "-png", str(pdf)
        ])
        with Image.open(io.BytesIO(png)) as source:
            page = source.convert("RGB")
        for theme, palette in PALETTES.items():
            card(page, *palette).save(
                DEST / f"{pdf.parent.name}-card-{theme}.png", optimize=True
            )

if __name__ == "__main__":
    main()
