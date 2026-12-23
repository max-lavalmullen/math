# The Five-Event Phase Diagram under Four-Wise Independence

Resolves which branch wins at every distance from uniform, including exact transition intervals and two upward jumps.

- [Read the paper (PDF)](Five_Event_Union_Phase_Diagram.pdf)
- [LaTeX source](Five_Event_Union_Phase_Diagram.tex)
- [Lean 4 source project](Lean/) — 30 repository-local source files, including the entrypoints and their dependency closure.
  - [OddTVFiveExact.lean](Lean/MathProofs/ThreeWiseSharp/OddTVFiveExact.lean)
  - [OddTVFiveJumps.lean](Lean/MathProofs/ThreeWiseSharp/OddTVFiveJumps.lean)

## Verify with Lean 4

The Lean directory is a self-contained source project with the same pinned Lean and Mathlib versions as the repository. The external Mathlib dependency is fetched using Lake; no compiled proof objects are bundled. From this problem folder:

```sh
cd Lean
lake exe cache get
lake build
lake env lean MathProofs/ThreeWiseSharp/OddTVFiveExact.lean
lake env lean MathProofs/ThreeWiseSharp/OddTVFiveJumps.lean
```

The copied Lean files are byte-identical to their canonical sources in [the shared proof library](../MathProofs/). The copy makes this problem independently browsable; the canonical paths remain for the repository-wide build. The manuscript and any attached audit state the precise verification scope.

[Problem-local SHA-256 manifest](SOURCE.sha256) covers the paper, its source, and the included proof project. Run sha256sum -c SOURCE.sha256 from this folder to check integrity.
