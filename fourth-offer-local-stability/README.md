# Sharp First-Order Stability of the Three-Offer Order-Information Extremizer under a Fourth Offer

Starting from the sharp compactified three-offer instance, this note proves a quantitative improvement for any fourth nonnegative integrable offer of mean at most 1/4 at the fixed triple. It then allows simultaneous arbitrary fixed first-order changes of the escaped mean, both middle binary levels and its mixing probability, along with a fourth offer drawn from a rare mixture of any fixed nonnegative integrable law. For the ordinary rare-spike approximation of the first offer, the sharp right derivative of the additive gap is (27 − 2√102)/321, with sharp ratio slope approximately 0.01581354 under the specified normalization. The result is local along fixed directions; it is not an unrestricted four-offer sharp bound.

- [Read the paper (PDF)](Fourth_Offer_Local_Stability.pdf)
- [LaTeX source](Fourth_Offer_Local_Stability.tex)
- [Lean 4 source project](Lean/) — all 61 repository-local source dependencies.
  - [Exact final statement audits](Lean/MathProofs/OrderValueFourthJointAudit.lean)
  - [Fixed-triple quantitative bound](Lean/MathProofs/OrderValueFourthDirectionRatio.lean)
  - [Exact eighteen-multiplier certificate](Lean/MathProofs/OrderValueJointEpigraph.lean)
  - [Ordinary stage validity](Lean/MathProofs/OrderValueRareJointLawValidity.lean)
  - [Ratio limit and eventual strict inequality](Lean/MathProofs/OrderValueRareJointRatio.lean)
  - [Sharp ratio derivative witness](Lean/MathProofs/OrderValueRareJointRatioWitness.lean)
  - [Axiom verification audit](LEAN_AUDIT.txt)
- [Exact certificate](certificate.json), [symbolic derivative DAG](symbolic.json) and [independent rational checker](check_certificate.py).

## Verify with Lean 4

The Lean subdirectory includes Lean 4.22.0, pinned Mathlib manifest, and build entrypoint. No compiled proof objects are bundled. From this problem folder:

```sh
cd Lean
lake exe cache get
python3 replay.py --jobs 2 --fresh
```

All sources were kernel-checked in the exact published namespace; 2 rebuilt in the final verification pass and 59 exact prior independent receipts revalidated. The --fresh flag independently rebuilds every source. Copied inputs are byte-identical to their shared canonical versions. [SHA-256 manifest](SOURCE.sha256) covers the paper and proof project. Run `sha256sum -c SOURCE.sha256` to check integrity, and `python3 check_certificate.py` to independently reconstruct the exact coefficient identity and witness. This is AI-assisted independent mathematical research commissioned by Maximilien Laval-Mullen, not an externally peer-reviewed publication.
