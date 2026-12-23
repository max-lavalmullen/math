# Two Least-Favorable Signal Strengths in Sequential Robust Learning

For repeated forecasts of one binary state with persistent unknown signal accuracy, proves a two-point least-favorable prior and shows that optimizing jointly over dates strictly improves on repeating the fixed-date minimax rule.

- [Read the paper (PDF)](Sequential_Robust_Learning.pdf)
- [LaTeX source](Sequential_Robust_Learning.tex)
- [Lean 4 source project](Lean/) — 3,708 repository-local source files, including the entrypoints and their dependency closure.
  - [SequentialPaperVerified.lean](Lean/MathProofs/SequentialPaperVerified.lean)

## Verify with Lean 4

The Lean directory is a self-contained source project with the same pinned Lean and Mathlib versions as the repository. The external Mathlib dependency is fetched using Lake; no compiled proof objects are bundled. From this problem folder:

```sh
cd Lean
lake exe cache get
lake build
lake env lean MathProofs/SequentialPaperVerified.lean
```

The copied Lean files are byte-identical to their canonical sources in [the shared proof library](../MathProofs/). The copy makes this problem independently browsable; the canonical paths remain for the repository-wide build. The manuscript and any attached audit state the precise verification scope.
The formalization checks the ordered-history reduction, the two headline claims and the printed Appendix bounds via exact rational certificates, not the historical binary64 implementation.

[Original release checksum manifest](Sequential_SOURCE.sha256) is preserved byte-for-byte; it uses the historical repository-root paths. The new problem-local manifest below uses the new directory layout.

[Problem-local SHA-256 manifest](SOURCE.sha256) covers the paper, its source, and the included proof project. Run sha256sum -c SOURCE.sha256 from this folder to check integrity.
