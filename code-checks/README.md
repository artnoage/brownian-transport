# What was checked

The two builds target Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. The logs replace the build machine's directory prefix with `build/` for portability. To repeat the evidence checks without invoking Lean, run the following at the project root.

```sh
python3 scripts/goal.py --check
python3 scripts/audit.py --replayed
```

1. **Statement identity.** [The comparison](../scripts/goal.py) checks the source hashes, reconstructs the proposition and R1 definitions, and compares all 935 bytes of the goal with the theorem in [Result.lean](../Torus/Result.lean).
2. **Modular proof.** [Compiler output](compile.txt) records one isolated build of each module in dependency order, followed by the axiom audit. The inventory covers 2,966 named declarations, including 2,353 named theorems and lemmas. Every result reported by `#print axioms` is accounted for. The only permitted dependencies are `propext`, `Classical.choice` and `Quot.sound`. Informational tactic suggestions may appear in the log. There were no compiler warnings.
3. **Kernel replay.** [The replay record](replay.txt) binds the source manifest and the compiled `Torus.Result` to the same build. The fresh Lean checker completed successfully. An independent build can follow the commands in the [main README](../README.md).
4. **Single-file proof.** The [export](../challenge/arxiv-2307.10325.lean) starts with the challenge statement import, includes the required Mathlib imports, and ends with `OMA.solution`. The challenge input is compiled separately. Its expected warning about the placeholder concerns the input statement. The candidate must elaborate the original type with no additional hypotheses. The guard checks the root declaration and the axiom report excludes `sorryAx`. [The record](challenge.json) includes the exact hashes.

## Challenge policy

The checked standalone candidate is 3,219,092 bytes after comment removal, compared with a 3,496,522-byte baseline. Its SHA-256 digest is `afbea3650e08ef9c7e96d7096b3818cd6d5f086d4dcbfab0e30e55ba2f0e83d1`. The ordinary submission lint stops at the 512 KiB size gate. The [problem-specific limits](https://github.com/lefttosolve2/open-math-agents/blob/main/tools/large_proofs.txt) are set by the maintainers. The local compilation does not confer an official verdict.
