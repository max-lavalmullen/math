# Pointwise and Worst-Case Regret in Persuasion with an Unknown Prior and Receiver Bias

Gives a logarithmic regret guarantee for each fixed regular finite instance, and proves that worst-case regret is at least order √T even on a compact three-state family.

- [Read the paper (PDF)](Joint_Prior_Bias_Persuasion.pdf)
- [LaTeX source](Joint_Prior_Bias_Persuasion.tex)
- [Lean 4 source project](Lean/) — 99 repository-local source files, including the entrypoints and their dependency closure.
  - [PersuasionPaperVerified.lean](Lean/MathProofs/PersuasionPaperVerified.lean)

## Verify with Lean 4

The Lean directory is a self-contained source project with the same pinned Lean and Mathlib versions as the repository. The external Mathlib dependency is fetched using Lake; no compiled proof objects are bundled. From this problem folder:

```sh
cd Lean
lake exe cache get
lake build
lake env lean MathProofs/PersuasionPaperVerified.lean
```

The copied Lean files are byte-identical to their canonical sources in [the shared proof library](../MathProofs/). The copy makes this problem independently browsable; the canonical paths remain for the repository-wide build. The manuscript and any attached audit state the precise verification scope.
The named audits check the pointwise logarithmic bound, compact-family square-root bounds, and the measurable signaling benchmark.

[Problem-local SHA-256 manifest](SOURCE.sha256) covers the paper, its source, and the included proof project. Run sha256sum -c SOURCE.sha256 from this folder to check integrity.
