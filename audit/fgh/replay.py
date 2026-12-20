from pathlib import Path
import argparse
import hashlib
import json
import os
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]
BIN = ROOT / "audit" / "tools"
EXE = ".exe" if os.name == "nt" else ""
EXPORT = BIN / "lean4export-15f6055e299ad5b89345e533cc2192f4cc00f659" / ".lake" / "build" / "bin" / ("lean4export" + EXE)
GOALS = """Tree3.tree3_fgh_linear_finite
Tree3.tree3_fgh_linear
Tree3.tree3_fgh_linear_window
Tree3.vertex_fgh_linear_window
Tree3.tree3_fgh_star_below
Tree3.tree3_fgh_linear_above
Tree3.tree3_fgh_input_range
Tree3.tree3_H_strict
Tree3.tree3_fgh_linear_order
Phi.F_far
Phi.linear_gap
Phi.cap_eq
Phi.step_D
Phi.mono_narrow
Phi.mono_linear
Phi.narrow_miss
Phi.cols_wt
Phi.Seed.Triple.fine_block
Phi.Seed.Triple.exclude_star
Phi.Seed.Triple.gate_run
Phi.Seed.Triple.star_lower
Tree3.tree3_fgh_finite_window
Tree3.vertex_fgh_finite_window
Tree3.tree3_fgh_inputs
Tree3.tree3_fgh_seed_below
Tree3.tree3_fgh_finite_above
Tree3.tree3_fgh_weak_window
Tree3.vertex_fgh_weak_window
Tree3.tree3_fgh_weak_above
Tree3.tree3_fgh_input_order
Phi.Finite.weak_spec
Phi.Finite.weak_upper
Phi.Address.upper
Phi.weak_exact
Phi.Pack.reflect
Phi.Seed.Legs.long_seed
Phi.Seed.Triple.lower_from
Tree3.tree3_fgh_window
Tree3.vertex_fgh_window
Tree3.tree3_fgh_adjacent
Tree3.tree3_fgh_refinement
Tree3.tree3_fgh_indices
Tree3.tree3_fgh_boundary
Tree3.tree3_fgh_above_index
Tree3.tree3_fgh_triple_below
Tree3.tree3_fgh_triple_above
Phi.Rate.log_length
Phi.Seed.Triple.separates
Phi.Seed.Triple.reduce
Phi.limit_room
Tree3.tree3_fgh_interval
Tree3.vertex_fgh_interval
Tree3.tree3_fgh_next_lower
Tree3.tree3_fgh_below
Tree3.tree3_fgh_floor
Tree3.tree3_fgh_exclusion
Tree3.tree3_fgh_comparison
Phi.block_power_eq
Phi.VV_eq
Phi.Seed.downV
Tree3.tree3_fgh_tighter
Tree3.tree3_fgh_threshold
Tree3.vertex_fgh_tighter
Phi.β_eq
Phi.multiple_eq
Phi.tower_eq
Phi.target_lt
Tree3.tree3_fgh
Tree3.tree3_fgh_strong
Tree3.vertex_fgh
Phi.φ_enumerates
Phi.φ_range
Phi.φ_zero
Phi.φ_unit
Phi.common_iff
Phi.φω_eq
Phi.ordinary_Λ
Phi.Λ_nf
Phi.Λ_lim
Phi.ordinary_fs
Phi.full_spec
Phi.fs_max
Phi.shortest
Phi.op_minimum
Phi.f_zero
Phi.f_succ
Phi.f_lim""".split()
ALLOWED = ["propext", "Classical.choice", "Quot.sound"]
DENY = {"sorryAx", "Lean.trustCompiler", "Lean.ofReduceBool", "Lean.ofReduceNat"}


def require(test, reason):
    if not test:
        raise ValueError(reason)


def digest(p):
    h = hashlib.sha256()
    with p.open("rb") as src:
        for block in iter(lambda: src.read(1024 * 1024), b""):
            h.update(block)
    return h.hexdigest()


def inspect(path, altered):
    names, ax, found = {0: ""}, [], {}
    blocked, last, false_id = set(), -1, None
    with path.open("rb") as src:
        for line in src:
            d = json.loads(line)
            if "in" in d:
                p = d["str"] if "str" in d else d["num"]
                pre = names[p["pre"]]
                names[d["in"]] = (pre + "." if pre else "") + str(p.get("str", p.get("i")))
            elif "ie" in d:
                require(d["ie"] == last + 1, "unexpected expression order")
                last = d["ie"]
                if "const" in d:
                    name = names[d["const"]["name"]]
                    if name in DENY:
                        blocked.add(name)
                    if name == "False":
                        false_id = last
            elif "il" not in d:
                (tag, item), = d.items()
                require(tag in ("meta", "quot", "def", "opaque", "thm", "axiom", "inductive"), tag)
                if tag == "meta":
                    print("metadata", item)
                if tag == "inductive":
                    require(not any(q["isUnsafe"] for k in ("types", "ctors", "recs")
                                    for q in item[k]), "unsafe inductive")
                require(not item.get("isUnsafe", False), "unsafe declaration")
                if tag == "def":
                    require(item["safety"] == "safe", "unsafe definition")
                if tag in ("def", "opaque", "thm"):
                    require(isinstance(item["value"], int), "missing body")
                if tag == "axiom":
                    ax.append(names[item["name"]])
                if tag == "thm":
                    name = names[item["name"]]
                    if name in GOALS:
                        require(name not in found, "duplicate " + name)
                        found[name] = item
    print("expressions", last + 1)
    print("all axioms", sorted(ax))
    print("forbidden references", sorted(blocked))
    require(sorted(ax) == sorted(ALLOWED) and not blocked, "axiom audit failed")
    require(set(found) == set(GOALS), "missing " + str(set(GOALS) - set(found)))
    for key in GOALS:
        print("theorem", key, "type", found[key]["type"], "proof", found[key]["value"])
    if altered:
        # The new declaration reuses the original proof verbatim. Only its
        # name and type change. Never modify an input file in place.
        require(false_id is not None, "False missing from export")
        n = max(names) + 1
        decl = dict(found[GOALS[0]], name=n, all=[n], type=false_id)
        shutil.copyfile(path, altered)
        with altered.open("ab") as out:
            for obj in ({"in": n, "str": {"pre": 0, "str": "WrongBound"}}, {"thm": decl}):
                out.write(json.dumps(obj, separators=(",", ":")).encode() + b"\n")
        print("negative control WrongBound : False, proof", decl["value"])


def check(work, tools, negative):
    inp = "Wrong.ndjson" if negative else "FGH.ndjson"
    config = dict(export_file_path=inp, use_stdin=False, num_threads=4, stack_size_bytes=67108864,
                  permitted_axioms=ALLOWED, unpermitted_axiom_hard_error=True,
                  nat_extension=True, string_extension=True, print_success_message=True,
                  pp_declars=[] if negative else GOALS, pp_to_stdout=True,
                  pp_options={"proofs": False, "width": 110})
    (work / "nanoda.json").write_text(json.dumps(config), encoding="utf-8")
    for i, tool in enumerate(tools):
        args = ["nanoda.json"] if not i else ["--verified", "--jobs=4", inp]
        print("checking", tool.name, inp, flush=True)
        r = subprocess.run([tool, *args], cwd=work, capture_output=True)
        text = (r.stdout + r.stderr).decode("utf-8", errors="replace")
        if negative:
            marker = "type mismatch in theorem" if i else "def_eq"
            require(r.returncode != 0 and marker in text, "unexpected negative check\n" + text[-1000:])
            print("rejected as expected", marker, "exit", r.returncode)
        else:
            marker = "declarations (--verified)" if i else "declarations with no errors"
            print(text.strip(), "exit", r.returncode)
            require(r.returncode == 0 and marker in text, "kernel check failed")


def main():
    ap = argparse.ArgumentParser(description="Export the FGH proof and replay it in three independent checkers.")
    ap.add_argument("--exporter", type=Path, default=EXPORT)
    ap.add_argument("--bin", type=Path, default=BIN)
    ap.add_argument("--keep", type=Path, help="save a new copy of the positive export")
    ap.add_argument("--negative", action="store_true", help="also expect rejection of a deliberately false conclusion")
    opt = ap.parse_args()
    tools = [opt.bin.resolve() / (p + EXE) for p in ("nanoda_bin", "con-ron", "con-leche")]
    exporter = opt.exporter.resolve()
    for exe in [exporter, *tools]:
        print(exe.name, digest(exe))
    subprocess.run(["lake", "build", "FGH"], cwd=ROOT, stdout=subprocess.DEVNULL, check=True)
    with tempfile.TemporaryDirectory(prefix="tree3-fgh-") as d:
        work = Path(d)
        good = work / "FGH.ndjson"
        with good.open("wb") as out:
            subprocess.run(["lake", "env", exporter, "FGH", "--", *GOALS], cwd=ROOT, stdout=out, check=True)
        print("FGH.ndjson", good.stat().st_size, "bytes, sha256", digest(good))
        inspect(good, work / "Wrong.ndjson" if opt.negative else None)
        check(work, tools, False)
        if opt.negative:
            check(work, tools, True)
        if opt.keep:
            with good.open("rb") as src, opt.keep.open("xb") as dest:
                shutil.copyfileobj(src, dest)
    print("PASS")


if __name__ == "__main__":
    main()
