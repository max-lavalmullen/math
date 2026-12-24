# Uniform Stability against Arbitrary Small-Mean Fourth Offers

For the fixed first-three directional families, the fourth offer may now be **any** integrable nonnegative law of mean epsilon, chosen independently anew at every epsilon. The low offer’s ordinary component may also spread according to an arbitrary nonnegative integrable shift. The sharp uniform ratio slope is approximately 0.01581354 under the stated normalization; the unrestricted four-offer infimum is still open.

- [Read the paper (PDF)](Uniform_Fourth_Offer_Stability.pdf)
- [LaTeX source](Uniform_Fourth_Offer_Stability.tex)
- [Lean 4 source project](Lean/) — all 95 repository-local source dependencies.
  - [Exact final statement audits](Lean/MathProofs/OrderValueUniformFourthAudit.lean)
  - [Regular low-atom spreading](Lean/MathProofs/OrderValueLowShiftStage.lean)
  - [Exact 34-weight certificate](Lean/MathProofs/OrderValueLowShiftEpigraph.lean)
  - [Finite profile net and positive-strike Lipschitz bound](Lean/MathProofs/OrderValueUniformFourth.lean)
  - [Panel nonexpansiveness](Lean/MathProofs/OrderValueFourthPanelError.lean)
  - [Uniform additive and ratio bounds](Lean/MathProofs/OrderValueUniformFourthRatio.lean)
  - [Actual uniform theorem and arbitrary fourth-law bridge](Lean/MathProofs/OrderValueUniformActual.lean)
  - [Sharp witness](Lean/MathProofs/OrderValueUniformSharpWitness.lean)
  - [Axiom verification audit](LEAN_AUDIT.txt)
- [Exact symbolic data and certificate](certificate.json) and [independent rational checker and finite-law examples](check_certificate.py).

## Verify with Lean 4

The Lean subdirectory includes Lean 4.22.0, pinned Mathlib manifest, and build entrypoint. No compiled proof objects are bundled. From this problem folder:

```sh
cd Lean
lake exe cache get
python3 replay.py --jobs 2 --fresh
```

All sources were kernel-checked in the exact published namespace. Twenty new canonical modules were independently checked across the low-shift and uniformity replays; the final pass rebuilt 2 and revalidated 93 exact dependency-bound receipts. The --fresh flag independently rebuilds every source. Copied inputs are byte-identical to their shared canonical versions. [SHA-256 manifest](SOURCE.sha256) covers the paper and proof project. Run `sha256sum -c SOURCE.sha256` to check integrity, and `python3 check_certificate.py` to reproduce the rational coefficient identity and finite-law checks. This is AI-assisted independent mathematical research commissioned by Maximilien Laval-Mullen, not an externally peer-reviewed publication.
