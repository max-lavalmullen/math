# The Sharp Price of Hidden Random Order with One Random Offer and Arbitrary Sure Offers

One arbitrary nonnegative integrable random offer and any number of nonnegative deterministic offers, on distinct labels, arrive in a uniform random permutation. The hidden-order optimum retains at least 24/25 of the announced-permutation optimum, strictly more whenever the latter is positive. For every horizon of at least three offers the exact infimum is 24/25, approached by a two-point rare-spike law with sure values 1, 3/2 and any number of zeros. The theorem covers arbitrary heterogeneous deterministic levels, extending the earlier repeated-sure-offer result. It does not claim a sharp bound for collections with multiple random offers.

- [Read the paper (PDF)](Heterogeneous_Sure_Offers.pdf)
- [LaTeX source](Heterogeneous_Sure_Offers.tex)
- [Lean 4 source project](Lean/) — all 61 exact repository-local source dependencies.
  - [Exact final statement audits](Lean/MathProofs/OrderValueHeterogeneousSure/Audit.lean)
  - [Actual labeled-permutation and Bellman model](Lean/MathProofs/OrderValueHeterogeneousSure/ActualModel.lean)
  - [Main arbitrary-integrable-law theorem](Lean/MathProofs/OrderValueHeterogeneousSure/Main.lean)
  - [Active-set deficit bounds](Lean/MathProofs/OrderValueHeterogeneousSure/Active.lean)
  - [Inactive-level pruning](Lean/MathProofs/OrderValueHeterogeneousSure/Prune.lean)
  - [Strict nonattainment](Lean/MathProofs/OrderValueHeterogeneousSure/Strict.lean)
  - [Explicit normalized sharp witness](Lean/MathProofs/OrderValueHeterogeneousSure/Witness.lean)
  - [Axiom verification audit](LEAN_AUDIT.txt)

## Verify with Lean 4

The Lean subdirectory includes Lean 4.22.0, pinned Mathlib manifest, and build entrypoint. No compiled proof objects are bundled. From this problem folder:

    cd Lean
    lake exe cache get
    python3 replay.py --jobs 2 --fresh

Every exact source module was kernel-checked in the published namespace. The --fresh flag independently rebuilds every source. Copied inputs are byte-identical to their shared canonical versions. [SHA-256 manifest](SOURCE.sha256) covers the paper and proof project. Run sha256sum -c SOURCE.sha256 to check integrity. This is AI-assisted independent mathematical research commissioned by Maximilien Laval-Mullen, not an externally peer-reviewed publication.
