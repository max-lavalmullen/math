# Multiblock Certificates for the Sharp Price of Hidden Random Order

Sharp exact retention at active counts 50–55 for one arbitrary nonnegative integrable random offer and heterogeneous sure labels. Multiblock conditional count inequalities give six rational certificates with strict nonattainment and matching actual two-point limiting witnesses; all six strictly beat the repeated-lower family. Arbitrary inactive labels are allowed.

- [Read the paper (PDF)](Multiblock_Hidden_Order.pdf)
- [LaTeX source](Multiblock_Hidden_Order.tex)
- [Independent exact rational certificate and count-table checker](verify_multiblock.py)
- [Self-contained Lean 4 source project](Lean/)
- [Final statement audit](Lean/MathProofs/OrderValueStrongAverage/MultiBlockAudit.lean)
- [Axiom verification audit](LEAN_AUDIT.txt)

## Verify

    sha256sum -c SOURCE.sha256
    python3 verify_multiblock.py
    cd Lean
    lake exe cache get
    python3 replay.py --jobs 2 --fresh

The supplementary checker reconstructs exact rational certificates and grouped stopping-value tables. It is not the proof. All named theorem statements were kernel-checked with Lean 4.22.0 and pinned Mathlib. AI-assisted independent mathematical research commissioned by Maximilien Laval-Mullen, not an externally peer-reviewed publication.
