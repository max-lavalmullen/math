# Second-Order Slack Rigidity and the Limiting Rank Profile of Hidden Random Order

For one arbitrary nonnegative integrable random offer and arbitrary deterministic sure labels, sharp second-order near-optimality forces three nonnegative certificate slacks to vanish jointly. The previous normalized sure-price and capped-moment deviations are now `o(1/sqrt(m))`. The mean revealed continuation value, measured on the crossing scale `sqrt(m)`, has the unique limiting linear profile `s/sqrt(2/5)` at every rank asymptotic to `s*sqrt(m)`. Arbitrarily many inactive labels are allowed. No exact third-order constant or full finite profile is claimed.

- [Read the paper (PDF)](Second_Order_Slack_Rigidity.pdf)
- [LaTeX source](Second_Order_Slack_Rigidity.tex)
- [Independent finite-panel slack and rank tests](verify_slack.py)
- [Self-contained Lean 4 source project](Lean/)
- [Final statement audit](Lean/MathProofs/OrderValueActiveSecondOrder/SlackAudit.lean)
- [Axiom verification audit](LEAN_AUDIT.txt)

## Verify

    sha256sum -c SOURCE.sha256
    python3 verify_slack.py
    cd Lean
    lake exe cache get
    python3 replay.py --jobs 2 --fresh

The finite-panel tests use exact rational subset recurrences and structural identities (high-precision decimals for the irrational crossing constant); they are supplementary tests, not the proof. All 15 named theorem statements were kernel-checked with Lean 4.22.0 and pinned Mathlib. AI-assisted independent mathematical research commissioned by Maximilien Laval-Mullen, not an externally peer-reviewed publication.
