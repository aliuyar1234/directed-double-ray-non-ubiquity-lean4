"""Write a deterministic distribution containing only the proof and its supporting material."""
from hashlib import sha256
from pathlib import Path
import json
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED

root = Path(__file__).resolve().parents[1]
wanted = [
    "README.md", "SOURCES.md", "VERIFICATION.md", "metadata.json", "PAPER.tex", "PAPER.pdf",
    "verify.sh", "verify-paper.sh", "lean/lean-toolchain", "lean/lakefile.toml",
    "lean/lake-manifest.json", "lean/standalone.py", "verification/lean.log",
    "verification/paper.log", "verification/priority.json", "verification/package.py"
]
for pattern in ["lean/*.lean", "lean/Cylinder/*.lean"]:
    wanted.extend(str(p.relative_to(root)) for p in sorted(root.glob(pattern)))

files = {name:(root/name).read_bytes() for name in sorted(wanted)}
meta = json.loads(files["metadata.json"])
assert meta["paper"]["sha256"] == sha256(files["PAPER.pdf"]).hexdigest()
assert b"All requested Lean checks passed." in files["verification/lean.log"]
assert b"Paper checks passed." in files["verification/paper.log"]
manifest = "".join(f"{sha256(data).hexdigest()}  {name}\n" for name,data in files.items())
(root / "SHA256SUMS").write_text(manifest)
files["SHA256SUMS"] = manifest.encode()
archive = root / "directed-double-ray-290.zip"
folder = "directed-double-ray-290"
with ZipFile(archive, "w", compression=ZIP_DEFLATED, compresslevel=9) as target:
    for name,data in files.items():
        z = ZipInfo(f"{folder}/{name}", date_time=(2026,12,17,0,0,0))
        z.create_system = 3
        z.external_attr = (0o100755 if name.endswith('.sh') else 0o100644) << 16
        target.writestr(z,data,compress_type=ZIP_DEFLATED,compresslevel=9)
with ZipFile(archive) as check:
    assert check.testzip() is None
    for name,data in files.items():
        assert check.read(f"{folder}/{name}") == data
digest = sha256(archive.read_bytes()).hexdigest()
(root / "directed-double-ray-290.zip.sha256").write_text(f"{digest}  {archive.name}\n")
print(len(files),"files",archive.stat().st_size,"bytes",digest)
