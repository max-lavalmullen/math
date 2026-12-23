# An Exact Union Profile in Odd Dimension under Almost-Full Independence

Gives an exact finite formula for every odd dimension, with attained bounds, a closed three-event profile, and a one-spike regime near uniformity.

- [Read the paper (PDF)](Exact_Odd_Dimension_TV_Union_Profile.pdf)
- [LaTeX source](Exact_Odd_Dimension_TV_Union_Profile.tex)
- [Lean 4 source project](Lean/) — 25 repository-local source files, including the entrypoints and their dependency closure.
  - [OddTVExact.lean](Lean/MathProofs/ThreeWiseSharp/OddTVExact.lean)
  - [OddTVSpike.lean](Lean/MathProofs/ThreeWiseSharp/OddTVSpike.lean)
  - [OddTVThree.lean](Lean/MathProofs/ThreeWiseSharp/OddTVThree.lean)

## Verify with Lean 4

The Lean directory is a self-contained source project with the same pinned Lean and Mathlib versions as the repository. The external Mathlib dependency is fetched using Lake; no compiled proof objects are bundled. From this problem folder:

```sh
cd Lean
lake exe cache get
lake build
lake env lean MathProofs/ThreeWiseSharp/OddTVExact.lean
lake env lean MathProofs/ThreeWiseSharp/OddTVSpike.lean
lake env lean MathProofs/ThreeWiseSharp/OddTVThree.lean
```

The copied Lean files are byte-identical to their canonical sources in [the shared proof library](../MathProofs/). The copy makes this problem independently browsable; the canonical paths remain for the repository-wide build. The manuscript and any attached audit state the precise verification scope.

[Problem-local SHA-256 manifest](SOURCE.sha256) covers the paper, its source, and the included proof project. Run sha256sum -c SOURCE.sha256 from this folder to check integrity.
