"""Check the upper half of Dstty's theorem against the shared address statement."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]
REV = "615d64d95d5ed194f5f5c62c6621d34569d80c66"


def check(repo, lean, build):
    src = repo / "lean"
    head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=repo, text=True).strip()
    if head != REV:
        raise SystemExit(f"Expected Dstty/weak-tree3 at {REV}, got {head}")
    subprocess.run(["git", "diff", "--exit-code", "HEAD", "--", "lean"], cwd=repo, check=True)
    print("Dstty/weak-tree3", head, flush=True)
    env = dict(os.environ, LEAN_PATH=str(build))
    version = subprocess.check_output([lean, "--version"], text=True, cwd=src, env=env).strip()
    print(version, flush=True)
    if "version 4.19.0," not in version:
        raise SystemExit("Use the Lean 4.19.0 executable for this separate check")

    seen = set()
    tracked = set(subprocess.check_output(
        ["git", "ls-files", "--", "lean"], cwd=repo, text=True).splitlines())

    def compile_module(name):
        if name == "Std" or name in seen:
            return
        if f"lean/{name}.lean" not in tracked:
            raise SystemExit(f"Unknown module {name}")
        file = src / (name + ".lean")
        for dep in re.findall(r"^import (\w+)", file.read_text(encoding="utf-8-sig"), re.M):
            compile_module(dep)
        output = build / (name + ".olean")
        subprocess.run([lean, "-o", str(output), file.name], cwd=src, env=env, check=True)
        seen.add(name)
        print(name, "OK", flush=True)

    compile_module("OpeningProgress")
    print("Modules in the import closure", len(seen), flush=True)
    check_interface(lean, build)


def check_interface(lean, build):
    env = dict(os.environ, LEAN_PATH=str(build))
    (build / "Phi").mkdir(exist_ok=True)
    for name in ["Phi/WeakSpec.lean", "audit/fgh/WeakLink.lean"]:
        digest = hashlib.sha256((ROOT / name).read_bytes()).hexdigest()
        print("SHA-256", name, digest, flush=True)
        out = build / name.replace("audit/fgh/", "").replace(".lean", ".olean")
        subprocess.run([lean, "-o", str(out), name], cwd=ROOT, env=env, check=True)
    print("Weak-tree address interface checked", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repo", type=Path, help="checkout of Dstty/weak-tree3")
    parser.add_argument("--lean", required=True, type=Path, help="path to Lean 4.19.0")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="tree3-weak-") as tmp:
        check(args.repo.resolve(), args.lean.resolve(), Path(tmp).resolve())
