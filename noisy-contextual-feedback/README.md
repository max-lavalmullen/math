# Decision Value under Noisy Contextual Feedback

A finite decision maker observes a candidate set containing a target known to an encoder. The decision maker can send contextual advice through a noisy channel; the encoder sends a discrete, error-free response but never sees the decoder's context or intended advice. This paper characterizes the corresponding worst-incidence success probability with finite independent shared randomness.

- [PDF](Noisy_Contextual_Feedback.pdf)
- [Editable LaTeX](Noisy_Contextual_Feedback.tex)
- [Lean 4 proof and reproducibility instructions](Lean/)
- [Exact source hashes](SOURCE.sha256)

## Results

- For any finite feedback channel and complete family of equal-sized contexts, the exact minimax value is the maximum average context success over pure encoder tables, attained by a uniform permutation seed.
- For binary feedback and forward alphabets with pair contexts, a four-type distance matrix gives an exact count objective. Balanced counts with the right parity and orientation solve every fixed-total problem, so the finite optimum reduces to a one-dimensional search.
- At fixed row total variation, the symmetric feedback channel minimizes and a one-deterministic-row channel maximizes this finite decision value. The large-universe limiting success is 3/4 + Δ²/(8m), with Δ the row total variation and m the smaller oriented diagonal entry. The score has a uniform error at most 1 relative to its continuous quadratic optimum.
- At fixed positive row TV, all finite pair-context values favor a one-sided channel over the symmetric channel even though neither is a garbling of the other. The three-item value and limit identify the unordered oriented channel parameters.
- Postprocessing (garbling) the feedback output cannot increase the decision value.

The model is cooperative, one-shot, and assumes that the shared seed is independent of the incidence. It is not a general source-coding rate region, a strategic-equilibrium result, or a claim of priority. Project lead: Maximilien Laval-Mullen; AI-assisted mathematical research and formalization: Dotshund. No external peer review is claimed.

## Verification

25 exact source modules independently replayed, 97 named final statements, 202 standard-only axiom reports. See [verification audit](LEAN_AUDIT.txt).

    sha256sum -c SOURCE.sha256
