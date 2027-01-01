# Macroscopic decision value under limited independence

Sharp feasible regions of localized macroscopic payoffs under exact fair k-wise independence, with constructive discrete moment laws for any fixed even or adjacent odd order and sharp noisy one-bit decision-value consequences. This extends the classical moment toolkit to simultaneous tail budgets and operational information value; it does not settle the finite-n all-ones problem or general equilibrium welfare.

- [Paper](Macroscopic_Decision_Value.pdf)
- [LaTeX source](Macroscopic_Decision_Value.tex)
- [Self-contained Lean project](Lean/)
- [Independent verification audit](LEAN_AUDIT.txt)
- [Proof-to-source map](PROOF_MAP.md)

## Verification

129 exact Lean 4.22.0 / Mathlib source modules independently replayed, 429 named final statements, 861 standard-only axiom reports. The pinned Lean project includes its exact source manifest, replay script and entrypoint.

    sha256sum -c SOURCE.sha256
    cd Lean
    lake exe cache get
    python replay.py

Project lead: Maximilien Laval-Mullen. AI-assisted research, formalization and drafting by Dotshund. No external peer review or priority claim.
