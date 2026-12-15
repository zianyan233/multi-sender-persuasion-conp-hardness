# Verification and scope

**Problem source:** [ICML 2024 · Hossain et al., §3.1, p. 5, equilibrium verification conjecture](https://raw.githubusercontent.com/mlresearch/v235/main/assets/hossain24c/hossain24c.pdf#page=5).

Lean 4.33.1 checks the exact-one reduction and Nash equivalence over real policies for a pure best-action selector. Complexity, mixed ties, local deviations, the alternative construction and membership are proved on paper. Sixteen axiom reports use only standard axioms.

The source and its [probe file](lean/Probe.lean) were compiled separately against the pinned Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474` with one worker and warnings treated as errors. Each named declaration in the [raw probe output](lean/axioms.log) depends only on a subset of `propext`, `Classical.choice` and `Quot.sound`. This is an axiom audit, not a replay of all Mathlib dependencies from scratch.

The Python checks include 325 small exact-one formulas and 255 formulas for the opposing-sender construction. They use exact rational arithmetic and do not replace the proof for arbitrary real deviations.

## Reproduce

From the repository root, with Lean via elan, Python 3.10+, Bash and a TeX installation:

```sh
sha256sum -c SHA256SUMS
python3 -I -B verification/verify.py | diff -u verification/verify.log -
(cd lean && lake exe cache get $(awk '/^(public )?import Mathlib\./ {print $NF}' Persuasion.lean))
bash lean/verify.sh
(cd paper && pdflatex -halt-on-error main.tex && pdflatex -halt-on-error main.tex)
```

The PDF is included. Rebuilding it can change its binary digest through metadata. The results are from an AI-assisted research preprint and have not been externally peer reviewed.
