"""Display selected lean4export terms with distinct, positional variable names.
This is an inspection aid, not a type checker. Keeps all arguments including
implicit arguments. Universe indices are export indices. Proof bodies omitted.
"""
import json
from array import array
from pathlib import Path
from functools import lru_cache

selected = """TreeAudit.Rooted.mk TreeAudit.Rooted.label TreeAudit.Rooted.anc
TreeAudit.Rooted.Inf TreeAudit.Rooted.Child TreeAudit.Rooted.Separate
TreeAudit.Rooted.Wiki TreeAudit.Rooted.Meets TreeAudit.Position
TreeAudit.Admissible TreeAudit.one_based_iff TreeAudit.one_based_result
Tree3.IsTREE3 Tree3.Reach Tree3.BadAt Tree3.VertexReach Tree3.vertex_result""".split()
names, declarations, offsets = {0:""}, {}, array("Q")
src = Path("WikiCheck.ndjson").open("rb")
pos = 0
for line in src:
    if b'"ie":' in line:
        offsets.append(pos)
    elif b'"il":' not in line:
        d = json.loads(line)
        if "in" in d:
            p = d["str"] if "str" in d else d["num"]
            pre = names[p["pre"]]
            names[d["in"]] = (pre+"." if pre else "") + str(p["str"] if "str" in p else p["i"])
        elif "inductive" in d:
            for ctor in d["inductive"]["ctors"]:
                declarations[names[ctor["name"]]] = ("ctor",ctor)
        elif "thm" in d or "def" in d:
            tag, info = next(iter(d.items()))
            declarations[names[info["name"]]] = (tag,info)
    pos += len(line)


@lru_cache(None)
def record(i):
    src.seek(offsets[i])
    d = json.loads(src.readline())
    if d.pop("ie") != i:
        raise ValueError("expression index mismatch")
    return d


def pp(i, env=()):
    d = record(i)
    if "const" in d:
        c = d["const"]
        return names[c["name"]] + ("@" + str(c["us"]) if c["us"] else "")
    if "bvar" in d:
        return env[-1-d["bvar"]]
    if "natVal" in d:
        return d["natVal"]
    if "sort" in d:
        return "Sort@" + str(d["sort"])
    if "proj" in d:
        p = d["proj"]
        return "(proj " + names[p["typeName"]] + " " + str(p["idx"]) + " " + pp(p["struct"],env) + ")"
    if "app" in d:
        args = []
        while "app" in d:
            args.append(pp(d["app"]["arg"],env))
            i = d["app"]["fn"]
            d = record(i)
        return "(" + pp(i,env) + " " + " ".join(reversed(args)) + ")"
    for k in ("lam","forallE","letE"):
        if k in d:
            b = d[k]
            # Index by lexical depth, so hygienic binder names cannot shadow one another.
            x = names[b["name"]].split(".")[0] + "_" + str(len(env))
            typ = pp(b["type"],env)
            val = (" := "+pp(b["value"],env)) if "value" in b else ""
            return ("("+k+" "+x+" : "+typ+val+",\n"+"  "*(len(env)+1)+
                    pp(b["body"],env+(x,))+")")
    raise ValueError(d)


for name in selected:
    kind, d = declarations[name]
    print(kind, name, "type",d["type"])
    print(pp(d["type"]))
    if kind == "def":
        print("value", d["value"])
        print(pp(d["value"]))
    print()
src.close()
