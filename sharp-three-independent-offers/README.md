# The Sharp Price of Hidden Random Order for Three Independent Offers

For three independent nonnegative integrable offers arriving in uniformly random order, at most one accepted, seeing labels only as they arrive retains at least (267 + 4√102)/321 ≈ 95.762622976% of the optimal expected value with the complete permutation announced in advance. This is the exact universal infimum over ordinary laws, not attained by any nonzero integrable instance. A two-binary-offer and one-sure-offer sequence approaches the bound. The paper also gives quantitative stability and characterizes every extremizing sequence after ordering and normalizing the means. This is distinct from a comparison with an offline prophet who sees all realized values.

- [Read the paper (PDF)](Sharp_Three_Offer_Order_Information.pdf)
- [LaTeX source](Sharp_Three_Offer_Order_Information.tex)
- [Lean 4 source project](Lean/) — all 5188 exact repository-local source dependencies
  - [Final theorem audit](Lean/MathProofs/OrderValueSharpGlobal/Core/GlobalSharpAudit.lean)
  - [Axiom verification audit](LEAN_AUDIT.txt)

## Verify with Lean 4

The Lean subdirectory includes Lean 4.22.0, pinned Mathlib manifest, and build entrypoint. No compiled proof objects are bundled. From this problem folder:

```sh
cd Lean
lake exe cache get
python3 replay.py --jobs 2 --fresh
```

All 5188 modules were independently kernel-checked in the exact published namespace, including the complete global certificate and 19 final theorem audits. The source closure matches the canonical shared sources byte for byte. The full replay can take substantial time and memory. [SHA-256 manifest](SOURCE.sha256) covers the paper and proof project. Run `sha256sum -c SOURCE.sha256` to verify integrity. This is AI-assisted independent mathematical research commissioned by Maximilien Laval-Mullen, with substantial mathematical exploration, writing and formalization by OpenAI's ChatGPT agent; not an externally peer-reviewed publication.
