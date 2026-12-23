# Equality in the Four-Element Three-Wise Correlation Gap

Classifies all equality cases for the sharp 11/16 retained value; proper primitive rays retain at least 7/10.

- [Read the paper (PDF)](Four_Element_Three_Wise_Equality.pdf)
- [LaTeX source](Four_Element_Three_Wise_Equality.tex)
- [Lean 4 source project](Lean/) — 136 repository-local source files, including the entrypoints and their dependency closure.
  - [ExactEquality.lean](Lean/MathProofs/ThreeWiseEquality/ExactEquality.lean)

## Verify with Lean 4

The Lean directory is a self-contained source project with the same pinned Lean and Mathlib versions as the repository. The external Mathlib dependency is fetched using Lake; no compiled proof objects are bundled. From this problem folder:

```sh
cd Lean
lake exe cache get
lake build
lake env lean MathProofs/ThreeWiseEquality/ExactEquality.lean
```

The copied Lean files are byte-identical to their canonical sources in [the shared proof library](../MathProofs/). The copy makes this problem independently browsable; the canonical paths remain for the repository-wide build. The manuscript and any attached audit state the precise verification scope.

[Problem-local SHA-256 manifest](SOURCE.sha256) covers the paper, its source, and the included proof project. Run sha256sum -c SOURCE.sha256 from this folder to check integrity.
