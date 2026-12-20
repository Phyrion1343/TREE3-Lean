"""Compare with the original modular project whose path is the first argument."""
from pathlib import Path
import sys
import re
import hashlib

base = Path(__file__).resolve().parent
original = Path(sys.argv[1]).resolve() if len(sys.argv)>1 else base.parent.parent
records = (original/"SHA256SUMS.txt").read_text(encoding="utf-8-sig").splitlines()
for line in records:
    digest, name = line.split(None,1)
    if hashlib.sha256((original/name).read_bytes()).hexdigest()!=digest.lower():
        raise ValueError(name)
print(len(records),"original SHA256 matches")
data = (base/"Tree3Standalone.lean").read_bytes()
if data != (original/"Tree3Standalone.lean").read_bytes():
    raise ValueError("standalone bytes differ")
print("identical standalone sha256",hashlib.sha256(data).hexdigest())
text = data.decode("utf-8").replace("\r\n","\n")
matches = list(re.finditer(r"(?m)^-- (Tree3(?:/\w+)?\.lean)\nsection\n",text))
expect = {p.relative_to(original).as_posix() for p in (original/"Tree3").glob("*.lean")}|{"Tree3.lean"}
if len(matches)!=len(expect) or set(m[1] for m in matches)!=expect or text[:matches[0].start()].strip()!="import Std":
    raise ValueError("module inventory mismatch")
for i,m in enumerate(matches):
    body = (original/m[1]).read_text(encoding="utf8")
    want = re.sub(r"(?m)^import [^\n]+\n","",body).strip()
    actual = text[m.end():matches[i+1].start() if i+1<len(matches) else len(text)]
    if want != actual.rstrip().removesuffix("end").strip():
        raise ValueError(m[1])
print("matched",len(matches),"module bodies after excluding imports and section wrappers")
# A supplementary plain-text scan only. The export and checker logs carry the proof audit.
pattern = r"\b(?:axiom|sorry|admit|native_decide|unsafe|implemented_by|extern|partial|opaque|elab|macro|syntax|initialize|run_cmd|run_tac)\b"
for path in [base/"Tree3Standalone.lean", *(base/f"Wiki{p}.lean" for p in ["Order","Represent","Check"])]:
    hits=re.findall(pattern,path.read_text(encoding="utf8"))
    print(path.name,"keyword hits",hits)
    if hits:
        raise ValueError("inspect source")
print("PASS")

