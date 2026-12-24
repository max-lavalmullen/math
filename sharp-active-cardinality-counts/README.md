# Exact Active-Cardinality Bounds and the All-Horizon Asymptotic Price of Hidden Random Order

For one nonnegative integrable random offer and arbitrary deterministic offers, the exact worst-case hidden-to-announced retention is 131/136 (three active lower sure labels) and 198/205 (four active lower sure labels). Both constants are sharp as infima through actual finite two-point laws. The scaled maximal loss converges to 2/5 over every large active cardinality, strengthening the earlier square-horizon limsup. No claim is made for exact larger finite counts or the several-random-offer problem.

- [Read the paper (PDF)](Sharp_Active_Counts.pdf)
- [LaTeX source](Sharp_Active_Counts.tex)
- [Lean 4 source project](Lean/) — all 70 exact repository-local dependencies.
  - [Exact final statement audits](Lean/MathProofs/OrderValueActiveCounts/Audit.lean)
  - [Three active labels](Lean/MathProofs/OrderValueActiveCounts/ExactActive3.lean)
  - [Four active labels](Lean/MathProofs/OrderValueActiveCounts/ExactActive4.lean)
  - [All-horizon asymptotic witness](Lean/MathProofs/OrderValueActiveCounts/AllActiveAsymptotic.lean)
  - [Axiom verification audit](LEAN_AUDIT.txt)
- [Three-label rational certificate](certificate-3.json) · [Four-label rational certificate](certificate-4.json) · [Independent arithmetic checker](verify_certificate.py)

## Verify

    python3 verify_certificate.py
    sha256sum -c SOURCE.sha256
    cd Lean
    lake exe cache get
    python3 replay.py --jobs 2 --fresh

The Lean project pins Lean 4.22.0 and Mathlib, with no bundled compiled objects. Source copies exactly match the canonical shared sources. Every theorem claimed in the paper has passed the exact source closure, final statement and standard-axiom audit. AI-assisted independent mathematical research commissioned by Maximilien Laval-Mullen, not an externally peer-reviewed publication.
