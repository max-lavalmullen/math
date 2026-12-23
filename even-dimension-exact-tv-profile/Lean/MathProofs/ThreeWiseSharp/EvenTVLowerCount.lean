import MathProofs.ThreeWiseSharp.EvenTVProductBridges
import Mathlib.Topology.Order.DenselyOrdered

namespace EvenTVBalance
open Set
noncomputable section

theorem physA_continuous (n k : ℕ) : Continuous (physA n k) := by
  unfold physA
  fun_prop

theorem physB_continuous (n k : ℕ) : Continuous (physB n k) := by
  unfold physB
  fun_prop

theorem branch_continuous (n k : ℕ) : Continuous (branchScore n k) := by
  change Continuous (fun l => branchScore n k l)
  simp only [branch_def]
  exact (continuous_const.sub (physA_continuous n k)).add (physB_continuous n k)

theorem lower_count_decreasing (n p q : ℕ) (hn : 4≤n) (hp : 1≤p)
    (hpq : p≤q) (hq : 2*q≤n) (l : ℝ)
    (hl : 0≤l) (hf : l≤((n-q:ℕ):ℝ)/n) :
    branchScore n q l≤branchScore n p l := by
  have hqn : q<n := by omega
  have hpn : p<n := by omega
  have hq0 : 1≤q := by omega
  have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hrq : 0<((n-q:ℕ):ℝ) := by exact_mod_cast (show 0<n-q by omega)
  let T := ((n-q:ℕ):ℝ)/n
  have hT : 0<T := div_pos hrq hn0
  have hT1 : T≤1-1/(n:ℝ) := by
    unfold T
    rw [Nat.cast_sub hqn.le]
    apply (div_le_iff₀ hn0).mpr
    have h1 : (1:ℝ)≤q := by exact_mod_cast hq0
    have E : (1-1/(n:ℝ))*(n:ℝ)=(n:ℝ)-1 := by field_simp [hn0.ne']
    rw [E]
    linarith
  let A := {s : ℝ | branchScore n q s≤branchScore n p s}
  have hAc : IsClosed A := isClosed_le (branch_continuous n q) (branch_continuous n p)
  have hI : Ico 0 T ⊆ A := by
    intro s hs
    have hs0 := hs.1
    have hsT := hs.2
    have hs1 : s<1-1/(n:ℝ) := hsT.trans_le hT1
    have hsq : s<((n-q:ℕ):ℝ)/n := hsT
    have hsp : s<((n-p:ℕ):ℝ)/n := hsq.trans_le
      (div_le_div_of_nonneg_right (by exact_mod_cast (show n-q≤n-p by omega)) hn0.le)
    have H := lower_count_continuous_monotonicity n hn s (p:ℝ) (q:ℝ) hs0 hs1
      (by exact_mod_cast hp) (by exact_mod_cast hpq) (by exact_mod_cast hq)
      (by simpa only [Nat.cast_sub hqn.le] using hsq)
    rw [expBranchA_eq_physA n p hp hpn s hs0 hs1,
        expBranchA_eq_physA n q hq0 hqn s hs0 hs1,
        expBranchB_eq_physB n p hp hpn s hs0 hsp,
        expBranchB_eq_physB n q hq0 hqn s hs0 hsq] at H
    change branchScore n q s ≤ branchScore n p s
    rw [branch_def,branch_def]
    linarith
  have hJ := closure_minimal hI hAc
  rw [closure_Ico hT.ne] at hJ
  exact hJ (show l∈Icc 0 T from ⟨hl,hf⟩)

#print axioms lower_count_decreasing
end
end EvenTVBalance
