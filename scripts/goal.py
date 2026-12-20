"""Reproduce the exact target and R1 propositions without importing unproved theorems."""
import hashlib
from pathlib import Path
import sys

root = Path(__file__).resolve().parents[1]
def source(name, digest):
    data = (root / "statements" / name).read_bytes()
    if hashlib.sha256(data).hexdigest() != digest:
        raise ValueError(f"{name} has changed. Check its definitions before regenerating.")
    return data.decode()

statement = source("arxiv-2307.10325.lean", "608dffef0266cb72b3291e51a9a1d394017d42c8a278dff6b19658d6968442ad")
reduction = source("arxiv-2307.10325.R1.lean", "9f635913154e6100bff42944d79e61fe8e815eb4cd143639a62d2fc9e9157338")
before, proposition = statement.split("theorem main :")
goal, after = proposition.split(" := by\n  sorry")
src = before + "def Goal : Prop :=" + goal + after
src += "\n" + reduction.split("\n", 1)[1].split("theorem main :")[0]
src += "end OMA.R_arxiv_2307_10325_R1\n"
out = root / "Torus/Problem.lean"
if "--check" in sys.argv:
    if src != out.read_text():
        raise ValueError("The goal is not synchronized with the statement")
    print("Exact target and R1 obligations match the pinned sources")
    result = (root / "Torus/Result.lean").read_text()
    if result.count("theorem main :") != 1:
        raise ValueError("Expected exactly one main theorem")
    actual_result = result.split("theorem main :")[1].split(" := by\n")[0]
    if actual_result != goal:
        raise ValueError("The proved statement differs from the original statement")
    if result.count("theorem OMA.solution : type_of% @OMA.S_arxiv_2307_10325.main :=") != 1:
        raise ValueError("Missing or duplicated solution declaration")
    print(f"Result.main matches the entire pinned target ({len(goal.encode())} bytes) without extra hypotheses")
    restriction = goal.replace("0 < p →", "0 < p → p < 1 →", 1)
    if restriction == goal:
        raise ValueError("Power hypothesis not found in the pinned statement")
    sublinear = (root / "Torus/Sublinear.lean").read_text()
    actual = sublinear.split("theorem main_sublinear :")[1].split(" := by\n")[0]
    if actual != restriction:
        raise ValueError("Specialization differs from the original statement beyond p < 1")
    print("main_sublinear matches the target with only the added hypothesis p < 1")
else:
    out.write_text(src)
