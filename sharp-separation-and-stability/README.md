# Sharp Separation and Stability for the Four-Element Three-Wise Correlation Gap

Sharp 19/27 coefficient for primitive rays other than the full hit and quantitative stability near the worst law.

- [Read the paper (PDF)](Sharp_Separation_and_Stability.pdf)
- [LaTeX source](Sharp_Separation_and_Stability.tex)
- [Lean 4 source project](Lean/) — 240 repository-local source files, including the entrypoints and their dependency closure.
  - [Release.lean](Lean/MathProofs/ThreeWiseSharp/Release.lean)

## Verify with Lean 4

The Lean directory is a self-contained source project with the same pinned Lean and Mathlib versions as the repository. The external Mathlib dependency is fetched using Lake; no compiled proof objects are bundled. From this problem folder:

```sh
cd Lean
lake exe cache get
lake build
lake env lean MathProofs/ThreeWiseSharp/Release.lean
```

The copied Lean files are byte-identical to their canonical sources in [the shared proof library](../MathProofs/). The copy makes this problem independently browsable; the canonical paths remain for the repository-wide build. The manuscript and any attached audit state the precise verification scope.

[Problem-local SHA-256 manifest](SOURCE.sha256) covers the paper, its source, and the included proof project. Run sha256sum -c SOURCE.sha256 from this folder to check integrity.
