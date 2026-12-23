# Uniqueness of Wasserstein Harmonic Maps with Partly Absolutely Continuous Boundary Data

Proves uniqueness on connected Lipschitz source domains when the boundary laws have densities on a subset of positive surface measure, even if the other boundary laws are singular.

- [Read the paper (PDF)](Wasserstein_Harmonic_Map_Uniqueness.pdf)
- [LaTeX source](Wasserstein_Harmonic_Map_Uniqueness.tex)
- [Lean 4 source project](Lean/) — 832 repository-local source files, including the entrypoints and their dependency closure.
  - [WassersteinPublishedAudit.lean](Lean/MathProofs/WassersteinPublishedAudit.lean)

## Verify with Lean 4

The Lean directory is a self-contained source project with the same pinned Lean and Mathlib versions as the repository. The external Mathlib dependency is fetched using Lake; no compiled proof objects are bundled. From this problem folder:

```sh
cd Lean
lake exe cache get
lake build
lake env lean MathProofs/WassersteinPublishedAudit.lean
```

The copied Lean files are byte-identical to their canonical sources in [the shared proof library](../MathProofs/). The copy makes this problem independently browsable; the canonical paths remain for the repository-wide build. The manuscript and any attached audit state the precise verification scope.
The separate general existence theorem cited by the paper is not reproved here.

[Original release checksum manifest](Wasserstein_SOURCE.sha256) is preserved byte-for-byte; it uses the historical repository-root paths. The new problem-local manifest below uses the new directory layout.

[Problem-local SHA-256 manifest](SOURCE.sha256) covers the paper, its source, and the included proof project. Run sha256sum -c SOURCE.sha256 from this folder to check integrity.
