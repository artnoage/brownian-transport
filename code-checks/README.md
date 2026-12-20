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

The [original challenge export](https://github.com/artnoage/brownian-transport/blob/v1.0/challenge/arxiv-2307.10325.lean) is preserved at the film release tag. The current proof takes a shorter route through [the common field](../Torus/UniqueField.lean) and [the sharp limits](../Torus/Result.lean). It uses the two convergence statements directly. The additional result about cubes whose side tends to infinity remains in the modular library.

| Export | Bytes |
| --- | ---: |
| Original export at v1.0 | 3,219,092 |
| Direct argument with the required declarations and ordinary spacing | 2,925,488 |
| Current export with tighter spacing | 2,691,223 |

The last row is the file we checked. Declaration selection follows the dependencies of `unique_common_field` and `CommonField.sharp_limits`, with two extra simplification lemmas about the zero-step chain. The export retains the names of the lemmas. For a readable source, start with the [modular proof](../Torus/Result.lean). To check the exact export, run `lake env python3 scripts/check_single.py` from the repository root after installing the dependencies.

The isolated check accepted the original target with no warnings in the candidate and only the three standard axioms. The [hash and lint record](challenge.json) also records the separate size rejection. The ordinary submission limit is 512 KiB. Only the maintainers can grant a [problem-specific allowance](https://github.com/lefttosolve2/open-math-agents/blob/main/tools/large_proofs.txt). The [problem page](https://lefttosolve.com/p/arxiv-2307.10325) records the official outcome.
