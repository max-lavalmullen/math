# Directed incidences and the limits of edge-averaged information value

A sharp separation for noisy contextual feedback: a binary feedback channel on a five-rim wheel has worst-incidence guarantee 2903/3200 and conditional-uniform edge guarantee 91/100. The proof gives a weighted decision representation, context-map comparisons, edge-reversal equality, exact primal and dual certificates, and a stable gap under channel perturbations. This is a finite cooperative decision comparison, not a general equilibrium welfare theorem.

- [Paper](Graph_Contextual_Decisions.pdf)
- [LaTeX source](Graph_Contextual_Decisions.tex)
- [Self-contained Lean project](Lean/)
- [Independent verification audit](LEAN_AUDIT.txt)
- [Exact integer enumeration](wheel_certificate.py)

## Verification

25 exact Lean 4.22.0 / Mathlib source modules independently replayed, 26 named final statements, 106 standard-only axiom reports. The separate integer certificate uses Python and SymPy (only exact rational computation). The pinned Lean project includes its exact source manifest, replay script and entrypoint.

    sha256sum -c SOURCE.sha256
    cd Lean
    lake exe cache get
    python replay.py

Project lead: Maximilien Laval-Mullen. AI-assisted research, formalization and drafting by Dotshund. No external peer review or priority claim.
