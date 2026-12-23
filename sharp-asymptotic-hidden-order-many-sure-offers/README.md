# The Sharp Asymptotic Price of Hidden Random Order with Many Sure Offers

Two independent nonnegative integrable offers of mean one and m sure unit offers arrive in a uniformly random permutation. The worst-case hidden-to-disclosed value ratio ρₘ satisfies **ρₘ ≥ 1 − (√11 − 3)/(m+1)**, and **(m+1)(1−ρₘ) → √11−3 ≈ 0.31662479**. The coefficient is asymptotically sharp, already approached using three-point laws. The proof covers arbitrary integrable laws and verifies the actual labelled-set and disclosed-permutation stopping values. This is a sharp leading-order result, not a closed form for each finite m or the unrestricted random-offer case.

- [Read the paper (PDF)](Sharp_Asymptotic_Order_Information_Many_Sure_Offers.pdf)
- [LaTeX source](Sharp_Asymptotic_Order_Information_Many_Sure_Offers.tex)
- [Lean 4 source project](Lean/) — 58 repository-local dependency modules.
  - [Final integrable sharp asymptotic and uniform bound](Lean/MathProofs/OrderValueManySure/ManySureRelease.lean)
  - [Sharp supremum limit](Lean/MathProofs/OrderValueManySure/ManySureAsymptotic.lean)
  - [Exact hidden recursion](Lean/MathProofs/OrderValueManySure/ManySureHiddenModel.lean)
  - [Exact revealed average](Lean/MathProofs/OrderValueManySure/ManySureRevealedAverage.lean)
  - [Axiom verification audit](LEAN_AUDIT.txt)

## Verify with Lean 4

The Lean subdirectory includes the pinned Lean 4.22.0 toolchain, Mathlib manifest, and an entrypoint importing the complete proof. No compiled proof objects are bundled. From this problem folder:

```sh
cd Lean
lake exe cache get
lake build
lake env lean MathProofs/OrderValueManySure/ManySureRelease.lean
```

All sources were rebuilt in the exact published namespace. The copied sources are byte-identical to their shared canonical versions. [SHA-256 manifest](SOURCE.sha256) covers the paper and proof project. Run `sha256sum -c SOURCE.sha256` to check integrity. This is AI-assisted mathematical research commissioned by Maximilien Laval-Mullen, not an externally peer-reviewed publication.
