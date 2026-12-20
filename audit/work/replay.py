"""Recheck both exported theorem sets and an expected failure. No network calls.
Use --rebuild with Lean 4.33.1 on PATH and --exporter to rebuild in a clean folder.
"""
from pathlib import Path
import argparse
import hashlib
import json
import os
import shutil
import subprocess
import sys
import tempfile
from check_export import ORIGINAL, ADDITIONAL, ANSWER

base = Path(__file__).resolve().parent
binext = ".exe" if os.name == "nt" else ""


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def require(test, msg):
    if not test:
        raise RuntimeError(msg)


def run(where, cmd, expected=0, require_text=None):
    print("+", " ".join(map(str, cmd)), flush=True)
    r = subprocess.run(cmd, cwd=where, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                       env=dict(os.environ, LEAN_PATH=str(where), PYTHONUTF8="1"))
    output = r.stdout.decode("utf8", errors="replace")
    print(output[-580:].strip(), "exit", r.returncode, flush=True)
    if expected is None:
        require(r.returncode != 0, "negative test accepted")
    else:
        require(r.returncode == expected, output[-2500:])
    if require_text:
        require(require_text in output, "missing expected checker output: " + require_text)
    return output


def tower_mod(h, a, b):
    # T(0)=1, T(h+1)=2^T(h). Compute modulo 2^a * 5^b.
    # For h >= 5 the exponent is at least 65536 so the 2^a residue is zero.
    # For odd factor 5^b reduce the exponent modulo phi(5^b)=4*5^(b-1).
    if h <= 4:
        return (1, 2, 4, 16, 65536)[h] % (2**a * 5**b)
    require(a <= 65536, "exponent lower bound")
    if not b:
        return 0
    e = tower_mod(h-1, 2, b-1)
    m = 5**b
    return ((pow(2, e, m) * pow(2**a, -1, m)) % m) * 2**a


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--bin", type=Path, default=base.parent / "tools",
                    help="directory containing nanoda_bin, con-ron and con-leche from Lean 4.35.0")
    ap.add_argument("--rebuild", action="store_true")
    ap.add_argument("--exporter", type=Path, help="path to lean4export built with 4.33.1")
    ap.add_argument("--lean4lean", type=Path, help="optional fresh replay on the rebuilt modules")
    opt = ap.parse_args()
    if opt.rebuild and not opt.exporter:
        ap.error("--rebuild needs --exporter")
    if opt.lean4lean and not opt.rebuild:
        ap.error("--lean4lean needs --rebuild")
    tools = [opt.bin.resolve() / (name+binext) for name in ("nanoda_bin","con-ron","con-leche")]
    for t in tools:
        print(t.name, sha(t))
    require(sha(base / "Tree3Standalone.lean") == "669c16dff8593b470bd66a60d6f0c559a89cd7582cc4d07d8c0671cced1e5b6d", "standalone changed")
    for h in (110,111,200):
        c = (4*tower_mod(h,100,100)-1) % 10**100
        print("independent arithmetic sample", h, str(c).zfill(100))
        require(str(c) == ANSWER, "decimal mismatch")
    with tempfile.TemporaryDirectory(prefix="tree3-audit-") as tmp:
        wd = Path(tmp)
        if opt.rebuild:
            run(wd, ["lean","--version"], require_text="version 4.33.1")
            for m in ("Tree3Standalone","WikiOrder","WikiRepresent","WikiCheck"):
                shutil.copyfile(base / (m+".lean"), wd / (m+".lean"))
                out = run(wd, ["lean","-o",m+".olean",m+".lean"])
                require("sorryAx" not in out and "declaration uses" not in out, "incomplete declaration")
            if opt.lean4lean:
                run(wd, [opt.lean4lean.resolve(),"--fresh","-v","WikiCheck"],
                    require_text="adding thmDecl TreeAudit.one_based_result")
        for name, module, cfg, goals in [
            ("Tree3","Tree3Standalone","nanoda.json",ORIGINAL),
            ("WikiCheck","WikiCheck","nanoda-wiki.json",ORIGINAL+ADDITIONAL),
        ]:
            filename = name+".ndjson"
            dst = wd / filename
            if opt.rebuild:
                with dst.open("wb") as out:
                    subprocess.run([opt.exporter.resolve(),module,"--",*goals], cwd=wd,
                                   env=dict(os.environ, LEAN_PATH=str(wd)), stdout=out, check=True)
                print("rebuilt", filename, sha(dst), "identical to bundled file", sha(dst)==sha(base / filename))
            else:
                shutil.copyfile(base / filename, dst)
                print("bundled", filename, sha(dst))
            flags = ["--wiki"] if name=="WikiCheck" else ["--negative","Wrong.ndjson"]
            run(wd, [sys.executable, base/"check_export.py", filename, *flags], require_text="PASS")
            run(wd, [tools[0],base/cfg], require_text="declarations with no errors")
            for checker in tools[1:]:
                run(wd,[checker,"--verified","--jobs=4",filename],require_text="declarations (--verified)")
        run(wd, [sys.executable,base/"read_terms.py"], require_text="thm TreeAudit.one_based_result")
        print("Expect three rejections of the modified last digit.")
        run(wd,[tools[0],base/"nanoda-wrong.json"],expected=None,require_text="def_eq")
        for checker in tools[1:]:
            run(wd,[checker,"--verified","--jobs=4","Wrong.ndjson"],expected=1,
                require_text="type mismatch in theorem")
        print("PASS: both positive inputs checked and the altered digit rejected.")


if __name__ == "__main__":
    main()

