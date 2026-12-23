# Compactification and Escaping First Moments in Finite-Horizon Order Information

The joint attainable hidden/revealed-order stopping values of arbitrary independent nonnegative integrable offers with fixed means admit an exact compactification. It uses mass and first-moment coordinates, allowing positive first moment at zero mass only in the compact boundary. The actual pair set is the no-escape image, its closure is the entire compact image, and each point of the closure is approximated by finite laws with exactly the original means. The unrestricted worst-case retention ratio is an attained minimum on the compactification, including the variable-normalized-mean problem; ordinary attainment holds precisely when a fixed-mean compactified minimizer has no escaped mean. An explicit uniform payoff-ceiling approximation bound holds for both values. No general numerical sharp retention constant is asserted.

- [Read the paper (PDF)](Compactification_of_Order_Information.pdf)
- [LaTeX source](Compactification_of_Order_Information.tex)
- [Lean 4 source project](Lean/) — all 50 repository-local source dependencies.
  - [Exact final statement audits](Lean/MathProofs/OrderValueHorizonCompactAudit.lean)
  - [Compactification and fixed cardinality](Lean/MathProofs/OrderValueHorizonCompactification.lean)
  - [Exact closure and attainment criterion](Lean/MathProofs/OrderValueHorizonClosure.lean)
  - [Escaped mean and compressed subsequence theorem](Lean/MathProofs/OrderValueHorizonEscape.lean)
  - [Variable-mean compactification](Lean/MathProofs/OrderValueHorizonGlobalCompact.lean)
  - [Quantitative bounded approximation](Lean/MathProofs/OrderValueHorizonApproximationRate.lean)
  - [Axiom verification audit](LEAN_AUDIT.txt)

## Verify with Lean 4

The Lean subdirectory includes Lean 4.22.0, pinned Mathlib manifest, and build entrypoint. No compiled proof objects are bundled. From this problem folder:

```sh
cd Lean
lake exe cache get
python3 replay.py --jobs 2 --fresh
```

All sources were kernel-checked in the exact published namespace; 6 rebuilt in this verification pass and 44 exact prior independent receipts revalidated. The --fresh flag independently rebuilds every source. Copied inputs are byte-identical to their shared canonical versions. [SHA-256 manifest](SOURCE.sha256) covers the paper and proof project. Run `sha256sum -c SOURCE.sha256` to check integrity. This is AI-assisted independent mathematical research commissioned by Maximilien Laval-Mullen, not an externally peer-reviewed publication.
