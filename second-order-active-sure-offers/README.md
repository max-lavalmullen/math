# The Sharp Second-Order Price of Hidden Random Order with One Random Offer and Arbitrary Sure Offers

For one arbitrary nonnegative integrable random offer and arbitrary deterministic offers, the worst loss Λₘ from not knowing the uniformly random permutation in advance, with m active lower sure labels, satisfies Λₘ = 2/(5m) − 2√10/(25m^(3/2)) + o(m^(-3/2)). The uniform converse and matching two-level actual finite-law construction hold at every sufficiently large integer horizon. This is a sharp second-order result for this entire class, not an exact optimal finite-m classification or the multiple-random-offer case.

- [Read the paper (PDF)](Sharp_Second_Order_Active_Sure_Offers.pdf)
- [LaTeX source](Sharp_Second_Order_Active_Sure_Offers.tex)
- [Self-contained Lean 4 source project](Lean/) — all 93 exact repository-local dependencies.
  - [Final statement audit](Lean/MathProofs/OrderValueActiveSecondOrder/Audit.lean)
  - [Uniform actual-integrable upper bound](Lean/MathProofs/OrderValueActiveSecondOrder/UniversalActual.lean)
  - [Matching actual finite-law construction at every horizon](Lean/MathProofs/OrderValueActiveSecondOrder/MatchingActual.lean)
  - [Axiom verification audit](LEAN_AUDIT.txt)

## Verify

    sha256sum -c SOURCE.sha256
    cd Lean
    lake exe cache get
    python3 replay.py --jobs 2 --fresh

The project pins Lean 4.22.0 and Mathlib, with no bundled compiled objects. Source copies exactly match canonical shared sources. Main claims passed the exact source closure, final statement and standard-axiom audit. AI-assisted independent mathematical research commissioned by Maximilien Laval-Mullen, not an externally peer-reviewed publication.
