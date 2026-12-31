# Decision Value under Communication Budgets

An exact finite decision architecture envelope and expected-cardinality resource-price dual for stochastic encoders and decoders with common randomness. Translation-invariant additive channels reduce to weighted covering geometry: positive channels can exhibit a strict hard-versus-expected alphabet gap, equal full-observation payoffs can conceal distinct constrained values, and joint compression can attain full decision accuracy with fewer messages than separate compression.

- [Paper (PDF)](Decision_Value_under_Communication_Budgets.pdf)
- [LaTeX](Decision_Value_under_Communication_Budgets.tex)
- [Lean project](Lean/)
- [Final statements](Lean/MathProofs/DecisionCapacityPaper.lean)
- [Verification audit](LEAN_AUDIT.txt)

## Verify

    sha256sum -c SOURCE.sha256
    cd Lean
    lake exe cache get
    python3 replay.py --jobs 2 --fresh

Lean 4.22.0 with pinned Mathlib; 76 repository-local modules and 69 final axiom-audited statements. The paper distinguishes hard alphabet cardinality from expected alphabet cardinality, not binary prefix-code length. AI-assisted research directed by Maximilien Laval-Mullen, not externally peer reviewed.
