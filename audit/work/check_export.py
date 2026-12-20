"""Read lean4export 3.1 NDJSON, audit dependencies, optionally make a failing test.
No Lean installation needed. This script does not implement a kernel.
"""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import shutil

ORIGINAL = "Tree3.tree3_mod Tree3.vertex_result Tree3.shape Tree3.V.emb_iff_induced Tree3.V.bijective_of_size Tree3.V.nodup_vertices Tree3.V.mem_vertices Tree3.V.lca_greatest Tree3.V.lca_common".split()
ADDITIONAL = "TreeAudit.Rooted.wiki_iff TreeAudit.Rooted.exists_inf TreeAudit.represent TreeAudit.embedding_iff TreeAudit.attain_iff TreeAudit.wiki_reach TreeAudit.maximum_iff TreeAudit.standard_result TreeAudit.labels_differ TreeAudit.ordered_bound TreeAudit.index_iff TreeAudit.one_based_iff TreeAudit.one_based_result TreeAudit.two_positions".split()
ANSWER = "7690275548760900376071959421557083648485131366514498280582114787490400639413352394460301413731794943"
ALLOWED = {"Classical.choice", "propext", "Quot.sound"}
FORBIDDEN = {"sorryAx", "Lean.trustCompiler", "Lean.ofReduceBool", "Lean.ofReduceNat"}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("file", type=Path)
    ap.add_argument("--wiki", action="store_true", help="also require all external-definition results")
    ap.add_argument("--negative", type=Path, help="write a separate export with a deliberately wrong last digit")
    opt = ap.parse_args()
    required = ORIGINAL + (ADDITIONAL if opt.wiki else [])
    count, names, axioms, found, blocked = Counter(), {0: ""}, set(), {}, set()
    # Only retain expression nodes that contain the decimal literal along application edges.
    uses = {}
    last = -1
    digest = hashlib.sha256()
    with opt.file.open("rb") as f:
        for line in f:
            digest.update(line)
            d = json.loads(line)
            if "in" in d:
                p = d["str"] if "str" in d else d["num"]
                pre = names[p["pre"]]
                suffix = str(p["str"] if "str" in p else p["i"])
                names[d["in"]] = (pre + "." if pre else "") + suffix
            elif "ie" in d:
                i = d["ie"]
                require(i == last + 1, "out-of-order expression index")
                last = i
                if "const" in d:
                    name = names[d["const"]["name"]]
                    if name in FORBIDDEN:
                        blocked.add(name)
                if d.get("natVal") == ANSWER or ("app" in d and any(x in uses for x in d["app"].values())):
                    uses[i] = d
            elif "il" in d:
                continue
            else:
                require(len(d) == 1, "unexpected top-level keys")
                tag, item = next(iter(d.items()))
                require(tag in ("axiom","def","opaque","inductive","thm","quot","meta"), tag)
                count[tag] += 1
                if tag == "meta":
                    print("metadata", item)
                if tag == "inductive":
                    require(not any(r["isUnsafe"] for group in ("types","ctors","recs")
                                    for r in item[group]), "unsafe inductive")
                require(not item.get("isUnsafe", False), "unsafe declaration")
                if tag == "def":
                    require(item["safety"] == "safe", "non-safe definition")
                if tag in ("thm", "def", "opaque"):
                    require(isinstance(item["value"], int), "missing body")
                if tag == "axiom":
                    axioms.add(names[item["name"]])
                if tag == "thm":
                    name = names[item["name"]]
                    if name in required:
                        require(name not in found, "duplicate theorem")
                        found[name] = item
    print("file", opt.file.name, "sha256", digest.hexdigest())
    print("records", dict(count), "expressions", last+1)
    print("axiom declarations", sorted(axioms))
    print("references to", sorted(FORBIDDEN), "found", sorted(blocked))
    require(axioms == ALLOWED and count["axiom"] == len(ALLOWED), "axiom mismatch")
    require(not blocked, "forbidden reference")
    require(set(found) == set(required), "missing " + str(set(required)-set(found)))
    for n in required:
        print("theorem", n, "type", found[n]["type"], "proof", found[n]["value"])
    goal = found["Tree3.tree3_mod"]
    require(goal["type"] in uses and len(ANSWER) == 100, "literal not in checked type")
    print("decimal literal in Tree3.tree3_mod", ANSWER)
    print("PASS")
    if opt.negative:
        # The original file is an untouched prefix. A fresh theorem reuses the
        # same proof expression with a cloned type in which only 3 changes to 4.
        bad_name = max(names)+1
        extra = [{"in":bad_name,"str":{"pre":0,"str":"WrongLastDigit"}}]
        changed = {}
        def copy(i):
            nonlocal last
            if i in changed:
                return changed[i]
            if i not in uses:
                return i
            d = uses[i]
            if "natVal" in d:
                node = {"natVal":str(int(ANSWER)+1)}
            else:
                node = {"app":{k:copy(v) for k,v in d["app"].items()}}
            last += 1
            extra.append(dict(node, ie=last))
            changed[i] = last
            return last
        typ = copy(goal["type"])
        extra.append({"thm":dict(goal, name=bad_name, all=[bad_name], type=typ)})
        require(typ != goal["type"], "test did not change type")
        with opt.negative.open("xb") as out, opt.file.open("rb") as src:
            shutil.copyfileobj(src, out)
            for line in extra:
                out.write(json.dumps(line, separators=(",", ":")).encode() + b"\n")
        print("negative test", opt.negative.name, "WrongLastDigit", "type", typ,
              "proof", goal["value"], "modified literal", int(ANSWER)+1)


if __name__ == "__main__":
    main()

