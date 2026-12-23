# Exact Total-Variation Profiles for a Union under Almost-Full Independence in Even Dimension

Determines the minimum achievable optimal union probability at every total-variation distance from the uniform marginal vector, for every even dimension at total mass one.

- [Read the paper (PDF)](Even_Dimension_Exact_TV_Profile.pdf)
- [LaTeX source](Even_Dimension_Exact_TV_Profile.tex)
- [Lean 4 source project](Lean/) — 26 repository-local source files, including the entrypoints and their dependency closure.
  - [EvenTVExactProfile.lean](Lean/MathProofs/ThreeWiseSharp/EvenTVExactProfile.lean)

## Verify with Lean 4

The Lean directory is a self-contained source project with the same pinned Lean and Mathlib versions as the repository. The external Mathlib dependency is fetched using Lake; no compiled proof objects are bundled. From this problem folder:

```sh
cd Lean
lake exe cache get
lake build
lake env lean MathProofs/ThreeWiseSharp/EvenTVExactProfile.lean
```

The copied Lean files are byte-identical to their canonical sources in [the shared proof library](../MathProofs/). The copy makes this problem independently browsable; the canonical paths remain for the repository-wide build. The manuscript and any attached audit state the precise verification scope.

[Problem-local SHA-256 manifest](SOURCE.sha256) covers the paper, its source, and the included proof project. Run sha256sum -c SOURCE.sha256 from this folder to check integrity.
