"""Build the paper, keeping the six GB1 glyphs in the contributor line searchable."""

from argparse import ArgumentParser
from pathlib import Path
import os
import re
import subprocess
import tempfile

from pypdf import PdfReader, PdfWriter
from pypdf.generic import DecodedStreamObject, NameObject

PAPER = Path(__file__).resolve().parents[1] / "paper"
NAME = "primorial-steps"
CREDIT = "由 Gemini 4 Neon 与 GPT-6.3 Astra 一起完成"
# FandolSong-Regular uses Adobe-GB1 CIDs with the Identity-H encoding.
# These are character identifiers for the six Chinese glyphs in the byline.
GB1 = dict(zip((0x10AE, 0x10D0, 0x1042, 0x0C0F, 0x0E9B, 0x04EE), "由与一起完成", strict=True))


def check(ok, message):
    if not ok:
        raise ValueError(message)


def mapping():
    entries = "\n".join(f"<{cid:04X}> <{ord(s):04X}>" for cid, s in GB1.items())
    stream = DecodedStreamObject()
    stream.set_data(f"""/CIDInit /ProcSet findresource begin
12 dict begin
begincmap
/CIDSystemInfo << /Registry (Adobe) /Ordering (UCS) /Supplement 0 >> def
/CMapName /FandolSong-Credit-UCS def
/CMapType 2 def
1 begincodespacerange
<0000> <FFFF>
endcodespacerange
{len(GB1)} beginbfchar
{entries}
endbfchar
endcmap
CMapName currentdict /CMap defineresource pop
end
end
""".encode("ascii"))
    return stream


def searchable(src, out):
    check(src.resolve() != out.resolve(), "input and output must be distinct")
    writer = PdfWriter(src, incremental=True)
    page = writer.pages[0]
    fonts = page["/Resources"]["/Font"]
    changed = False
    for name, ref in fonts.items():
        font = ref.get_object()
        if "/ToUnicode" in font:
            continue
        check("FandolSong-Regular" in font["/BaseFont"] and
              font["/Encoding"] == "/Identity-H" and
              font["/DescendantFonts"][0].get_object()["/CIDSystemInfo"]["/Ordering"] == "GB1",
              "unrecognized font without Unicode map")
        codes = []
        current = None
        for args, op in page.get_contents().operations:
            if op == b"Tf":
                current = args[0]
            if current == name and op in {b"TJ", b"Tj"}:
                for s in (args[0] if op == b"TJ" else args):
                    if not hasattr(s, "original_bytes"):
                        continue
                    raw = s.original_bytes
                    check(len(raw) % 2 == 0, "invalid CID")
                    codes.extend(int.from_bytes(raw[j:j+2], "big") for j in range(0, len(raw), 2))
        check(codes == list(GB1), "different Chinese glyphs")
        font[NameObject("/ToUnicode")] = writer._add_object(mapping())
        changed = True
    if changed:
        writer.write(out)
    else:
        out.write_bytes(src.read_bytes())
    check(out.read_bytes().startswith(src.read_bytes()), "changed rendering input")
    return verify(out)


def verify(path):
    reader = PdfReader(path, strict=True)
    check(CREDIT in " ".join(reader.pages[0].extract_text().split()), "unreadable credit")
    check(not reader.is_encrypted, "unexpected encrypted document")
    fonts = set()
    for page in reader.pages:
        box = page.mediabox
        check(abs(float(box.width)-595.276) < .1 and abs(float(box.height)-841.89) < .1,
              "page differs from A4")
        for ref in page["/Resources"]["/Font"].values():
            font = ref.get_object()
            check("/ToUnicode" in font, "missing Unicode map")
            desc = font["/DescendantFonts"][0].get_object()["/FontDescriptor"]
            check(any(t in desc for t in ("/FontFile", "/FontFile2", "/FontFile3")), "unembedded font")
            fonts.add(str(font["/BaseFont"]))
    print(f"{len(reader.pages)} A4 pages. {len(fonts)} embedded fonts, all with Unicode maps.")


def build(dest, cached):
    with tempfile.TemporaryDirectory() as tmp:
        env = dict(os.environ, SOURCE_DATE_EPOCH="1798243200")
        command = ["tectonic", "--keep-logs", "-o", tmp, str(PAPER / (NAME+".tex"))]
        if cached:
            command.insert(1, "-C")
        process = subprocess.run(command, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        log = process.stdout.decode("utf-8", "replace")
        if process.returncode:
            print(log)
            raise SystemExit(process.returncode)
        log += "\n" + (Path(tmp) / (NAME+".log")).read_text(encoding="utf-8", errors="replace")
        problems = [line for line in log.splitlines() if re.search(
            r"warning:|^!|^error:|overfull|underfull|missing character|undefined references",
            line, re.I)]
        check(not problems, problems)
        print("TeX log clean.")
        searchable(Path(tmp) / (NAME+".pdf"), dest)


if __name__ == "__main__":
    arg = ArgumentParser(description=__doc__)
    arg.add_argument("--build", action="store_true", help="run Tectonic and rebuild the PDF")
    arg.add_argument("--cached", action="store_true", help="only use cached TeX resources")
    arg.add_argument("--pdf", type=Path, default=PAPER / (NAME+".pdf"))
    a = arg.parse_args()
    if a.build:
        build(a.pdf, a.cached)
    else:
        verify(a.pdf)
