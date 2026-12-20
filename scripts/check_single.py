"""Compile the isolated single-file proof after Lake has installed Mathlib.

Run from the root with lake env python3 scripts/check_single.py.
The statement contains an upstream placeholder. The candidate must prove the
target without depending on it. This script does not check challenge policy.
"""
from pathlib import Path
import tempfile
import hashlib
import json
import os
import subprocess
import re
import secrets

root = Path(__file__).resolve().parents[1]
record = json.loads((root / "code-checks/challenge.json").read_text())
stmt = (root / "statements/arxiv-2307.10325.lean").read_bytes()
proof = (root / "challenge/arxiv-2307.10325.lean").read_bytes()
for src, name in [(stmt, "statement"), (proof, "candidate")]:
    if hashlib.sha256(src).hexdigest() != record[name + "_sha256"]:
        raise SystemExit(f"Unexpected {name} digest")
marker = "audit_" + secrets.token_hex(16)
guard = f"""
example : type_of% @_root_.OMA.S_arxiv_2307_10325.main := _root_.OMA.solution
#print "{marker}"
#print axioms _root_.OMA.solution
"""
with tempfile.TemporaryDirectory(dir=root / ".lake") as workdir:
    work = Path(workdir)
    module = work / "OMAStatements" / "S_arxiv_2307_10325.lean"
    module.parent.mkdir()
    module.write_bytes(stmt)
    (work / "Candidate.lean").write_bytes(proof + guard.encode())
    env = dict(os.environ)
    env["LEAN_PATH"] = os.pathsep.join([str(work)] + [
        str(Path(p).resolve()) for p in env.get("LEAN_PATH", "").split(os.pathsep) if p
    ])
    opt = ["lean", "--root=" + str(work), "-j2", "-M12288", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false"]
    subprocess.run(opt + ["-o", str(module.with_suffix(".olean")), str(module)],
                   env=env, cwd=work, check=True)
    res = subprocess.run(opt + ["Candidate.lean"], env=env, cwd=work,
                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    print(res.stdout)
    res.check_returncode()
    head, sep, report = res.stdout.rpartition(marker)
    match = re.search(r"'OMA\.solution' depends on axioms:\s*\[([^\]]*)\]", report)
    if not sep or not match or "warning:" in head or "sorryAx" in res.stdout:
        raise SystemExit("Missing or unexpected candidate audit")
    if set(re.split(r",\s*", match[1])) != set(record["oma_solution_axioms"]):
        raise SystemExit("Unexpected axiom list")
    print("The isolated solution has the expected type and axioms.")
