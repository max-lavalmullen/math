# Sharp sequential information acquisition: the entire cost schedule

For any nondecreasing cumulative cost schedule c_0=0,...,c_n, binary states and actions, arbitrary finite marginal experiments, and unrestricted fixed-ex-ante joint dependence, adaptive acquisition improves on the best precommitted marginal source by at most sum_i max(0,1-2*c_i)*(c_i-c_(i-1)). Three-symbol erasure experiments attain this bound for every schedule; optimizing over schedules gives exactly n/(4(n+1)). The proof constructs one least-favorable joint law for every prefix and uses cumulative stopped certainty and Abel comparison.

- [Read the paper (PDF)](Sharp_Sequential_Information_Cost_Schedule.pdf)
- [LaTeX source](Sharp_Sequential_Information_Cost_Schedule.tex)
- [Self-contained Lean 4 source project](Lean/)
- [Final statement audit](Lean/MathProofs/DecisionStoppingTimingHorizonCompleteFinal.lean)
- [Axiom verification audit](LEAN_AUDIT.txt)
- [Independent exact cost schedules and robust LP audit](Audit/audit-vector.py)

## Verify

    sha256sum -c SOURCE.sha256
    python3 Audit/audit-vector.py   # requires numpy and scipy
    cd Lean
    lake exe cache get
    python3 replay.py --jobs 2 --fresh

The theorem proof is independently kernel-checked in Lean 4.22.0 with pinned Mathlib. AI-assisted independent mathematical research directed by Maximilien Laval-Mullen, not externally peer reviewed.
