# Robust Directional Stability under Contamination, Atom Spreading, and Rare-Spike Rates

This extends the sharp local four-offer stability theorem from affine level movements to arbitrary first-order contamination of the first three laws, arbitrary signed integrable random shifts of the middle and high atoms clipped at zero, and any finite first-order rate of the low rare-offer probability. With the fourth mean equal to epsilon, the exact sharp gap slope remains (27 − 2√102)/321 and the ratio slope is approximately 0.01581354 under the stated normalization. The theorem covers these fixed law families; the unrestricted four-offer infimum is still open.

- [Read the paper (PDF)](Robust_Fourth_Offer_Tangent.pdf)
- [LaTeX source](Robust_Fourth_Offer_Tangent.tex)
- [Lean 4 source project](Lean/) — all 75 repository-local source dependencies.
  - [Exact final statement audits](Lean/MathProofs/OrderValueRateSpreadAudit.lean)
  - [Rare-rate jet and probability validity](Lean/MathProofs/OrderValueRateJetStage.lean)
  - [Integrable random shifts, tail limits and clipping](Lean/MathProofs/OrderValueTailSpreadJet.lean)
  - [Scaled contamination excess and mixed stages](Lean/MathProofs/OrderValueMixtureJetStage.lean)
  - [Exact 32-weight certificate](Lean/MathProofs/OrderValueRateEpigraph.lean)
  - [Joint directional gap and revealed limit](Lean/MathProofs/OrderValueRateSpreadJetFinal.lean)
  - [Actual-law sharp gap and ratio, sharp witness](Lean/MathProofs/OrderValueRateSpreadJetActual.lean)
  - [Axiom verification audit](LEAN_AUDIT.txt)
- [Exact symbolic data and certificate](certificate.json) and [independent rational checker and finite-law examples](check_certificate.py).

## Verify with Lean 4

The Lean subdirectory includes Lean 4.22.0, pinned Mathlib manifest, and build entrypoint. No compiled proof objects are bundled. From this problem folder:

```sh
cd Lean
lake exe cache get
python3 replay.py --jobs 2 --fresh
```

All sources were kernel-checked in the exact published namespace; 14 rebuilt this verification pass and 61 exact prior independent receipts revalidated. The --fresh flag independently rebuilds every source. Copied inputs are byte-identical to their shared canonical versions. [SHA-256 manifest](SOURCE.sha256) covers the paper and proof project. Run `sha256sum -c SOURCE.sha256` to check integrity, and `python3 check_certificate.py` to reproduce the rational coefficient identity and finite-law checks. This is AI-assisted independent mathematical research commissioned by Maximilien Laval-Mullen, not an externally peer-reviewed publication.
