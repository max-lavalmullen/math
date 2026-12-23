# Beta Tails at Fixed Mean and a Sharp Equal-Stakes Binomial Bound

Classifies when a beta tail is monotone in concentration and proves the equal-stakes binomial bound whenever the interval from the trial probability to the threshold contains the reciprocal of a positive integer.

- [Read the paper (PDF)](Beta_Tails_and_Equal_Stakes.pdf)
- [LaTeX source](Beta_Tails_and_Equal_Stakes.tex)
- [Lean 4 source project](Lean/) — 48 repository-local source files, including the entrypoints and their dependency closure.
  - [BetaPaperAudit.lean](Lean/MathProofs/BetaPaperAudit.lean)

## Verify with Lean 4

The Lean directory is a self-contained source project with the same pinned Lean and Mathlib versions as the repository. The external Mathlib dependency is fetched using Lake; no compiled proof objects are bundled. From this problem folder:

```sh
cd Lean
lake exe cache get
lake build
lake env lean MathProofs/BetaPaperAudit.lean
```

The copied Lean files are byte-identical to their canonical sources in [the shared proof library](../MathProofs/). The copy makes this problem independently browsable; the canonical paths remain for the repository-wide build. The manuscript and any attached audit state the precise verification scope.

[Problem-local SHA-256 manifest](SOURCE.sha256) covers the paper, its source, and the included proof project. Run sha256sum -c SOURCE.sha256 from this folder to check integrity.
