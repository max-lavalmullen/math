# The Sharp Price of Hidden Random Order for Three Equal-Mean Offers

Exact sharp retention (26 + 8√34)/75 for independent nonnegative integrable equal-mean offers; identifies the finite-law limiting extremizers. The unequal-mean problem remains open.

- [Read the paper (PDF)](Equal_Mean_Sharp_Order_Information.pdf)
- [LaTeX source](Equal_Mean_Sharp_Order_Information.tex)
- [Lean 4 source project](Lean/) — 922 repository-local source files, including the entrypoints and their dependency closure.
  - [OrderValueEqualMeansRelease.lean](Lean/MathProofs/OrderValueEqualMeansRelease.lean)

## Verify with Lean 4

The Lean directory is a self-contained source project with the same pinned Lean and Mathlib versions as the repository. The external Mathlib dependency is fetched using Lake; no compiled proof objects are bundled. From this problem folder:

```sh
cd Lean
lake exe cache get
lake build
lake env lean MathProofs/OrderValueEqualMeansRelease.lean
```

The copied Lean files are byte-identical to their canonical sources in [the shared proof library](../MathProofs/). The copy makes this problem independently browsable; the canonical paths remain for the repository-wide build. The manuscript and any attached audit state the precise verification scope.

[Original release checksum manifest](Equal_Mean_Sharp_SOURCE.sha256) is preserved byte-for-byte; it uses the historical repository-root paths. The new problem-local manifest below uses the new directory layout.

[Problem-local SHA-256 manifest](SOURCE.sha256) covers the paper, its source, and the included proof project. Run sha256sum -c SOURCE.sha256 from this folder to check integrity.
