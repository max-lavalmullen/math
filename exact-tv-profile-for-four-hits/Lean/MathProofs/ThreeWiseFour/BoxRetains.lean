import MathProofs.ThreeWiseFour.BoxReal

namespace MathProofs.ConcaveCoverage.Box
open scoped BigOperators
open Finset
noncomputable section
def bit (j : M) (i : I) : ℝ := if b j i then 1 else 0

theorem plane_point {v : Ray} {z : Plane} (h : planesValid v z) (j : M) :
    (z 5 : ℝ) * (v j : ℝ) ≤ realPlane z (bit j) := by
  have h0 : (64:ℝ) * (z 5 : ℝ) * (v j : ℝ) ≤
      (dualNumerator z (probe (fun _ => 0) (fun _ => 64) j) : ℝ) := by
    exact_mod_cast h.2 j
  have hbit : asReal (probe (fun _ => 0) (fun _ => 64) j) = bit j := by
    funext i
    unfold asReal probe bit
    split <;> norm_num
  rw [plane_scale,hbit] at h0
  linarith only [h0]

theorem dual_bound {v : Ray} {z : Plane} (h : planesValid v z)
    (p : M → ℝ) (x : RV) (hp : ∀ j, 0 ≤ p j)
    (hm : ∑ j, p j = 1) (hx : ∀ i, ∑ j, p j * bit j i = x i) :
    (z 5 : ℝ) * (∑ j, p j * (v j : ℝ)) ≤ realPlane z x := by
  calc
    _ = ∑ j, p j * ((z 5 : ℝ) * (v j : ℝ)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      ring
    _ ≤ ∑ j, p j * realPlane z (bit j) := sum_le_sum (fun j _ =>
      mul_le_mul_of_nonneg_left (plane_point h j) (hp j))
    _ = realPlane z x := by
      simp only [realPlane,mul_add,mul_sum,Finset.sum_add_distrib,Finset.sum_mul,hm,one_mul]
      congr 1
      · rw [← Finset.sum_mul, hm, one_mul]
      · rw [sum_comm]
        apply sum_congr rfl
        intro i _
        rw [← hx i, mul_sum]
        apply sum_congr rfl
        intro j _
        ring

theorem parity_bound {v : Ray} {k : Option M} (h : branchValid v k = true)
    (x : RV) (d : ℝ) (hd : 0 ≤ d)
    (hm : ∀ j : M, parityEven j = true → d ≤ productCell (b j) x) :
    realProduct v x - realPenalty k x ≤ realProduct v x - d * (signedMass v : ℝ) := by
  cases k with
  | none =>
    have hv : signedMass v = -1 := by simpa only [branchValid,beq_iff_eq] using h
    rw [realPenalty,hv]
    push_cast
    linarith
  | some j =>
    have hh : signedMass v=1 ∧ parityEven j=true := by
      simpa only [branchValid,Bool.and_eq_true,beq_iff_eq] using h
    rw [realPenalty,hh.1,Int.cast_one,mul_one]
    exact sub_le_sub_left (hm j hh.2) _

theorem tree_retains {v : Ray} {T : GridTree}
    (h : treeValid v (fun _ => 0) (fun _ => 64) T)
    (x : RV) (p : M → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (hp : ∀ j, 0 ≤ p j) (hp1 : ∑ j, p j = 1)
    (hpx : ∀ i, ∑ j, p j * bit j i = x i)
    (d : ℝ) (hd : 0 ≤ d) (hm : ∀ j : M, parityEven j = true → d ≤ productCell (b j) x) :
    (11/16:ℝ) * (∑ j, p j * (v j : ℝ)) ≤ realProduct v x - d * (signedMass v : ℝ) := by
  obtain ⟨lo,hi,k,z,hl,hx'⟩ := tree_covers h x (by simpa using hx)
  have v1 := dual_bound hl.2.1 p x hp hp1 hpx
  have v2 := leaf_real hl x hx'
  have v3 := parity_bound hl.1 x d hd hm
  have hz : 0 < (z 5 : ℝ) := by exact_mod_cast hl.2.1.1
  apply le_trans _ v3
  apply le_of_mul_le_mul_left _ hz
  nlinarith only [v1,v2]

#print axioms tree_retains
end
end MathProofs.ConcaveCoverage.Box
