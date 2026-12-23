import MathProofs.OrderValueSharpGlobal.Core.ShoulderConcentration
namespace SharpIntervals
open OrderValue OrderValueDyadic
open scoped BigOperators
open Finset
noncomputable section

/-- The smallest offer's truncated mean is controlled by the sharp gap. -/
theorem shoulder_lowest_truncated {n m k : ℕ} (X : Law n) (Y : Law m) (Z : Law k)
    (hab : mu X≤mu Y) (hbc : mu Y≤mu Z) (hc : mu Z=1)
    (root : FlexibleCoverBox unit) :
    cap X 1≤(2:ℝ)^40*(-(12*(R3 X Y Z-H3 X Y Z)-exactK*(3*H3 X Y Z))) := by
  have hb : mu Y≤1 := hc ▸ hbc
  have S := stabilityScore_ge_cap_flexible X Y Z hab hb
  have G := ordered_normalized_flexible_stability X Y Z hab hbc hc (flexible_cover_to_unit root)
  unfold stabilityConclusion at G
  norm_num at G ⊢
  linarith only [S,G]

/-- Every bounded 1-Lipschitz test of the smallest offer approaches its
value at zero, even though its mean has a positive limit. -/
theorem shoulder_lowest_test {n : ℕ} (X : Law n) (f : ℝ→ℝ)
    (lip : ∀ s t, |f s-f t|≤|s-t|) (bounded : ∀ s, |f s|≤1) :
    |(∑ i,X.p i*f (X.x i))-f 0|≤2*cap X 1 := by
  have point (i : Fin n) : |f (X.x i)-f 0|≤2*min (X.x i) 1 := by
    have nonneg := X.xp i
    have H := lip (X.x i) 0
    rw [sub_zero,abs_of_nonneg nonneg] at H
    rcases le_total (X.x i) 1 with q|q
    · rw [min_eq_left q]; linarith
    · rw [min_eq_right q]
      calc
        _ ≤ |f (X.x i)|+|f 0| := abs_sub _ _
        _ ≤ 2*1 := by linarith only [bounded (X.x i),bounded 0]
  have E : (∑ i,X.p i*f (X.x i))-f 0 =
      ∑ i,X.p i*(f (X.x i)-f 0) := by
    simp only [mul_sub,sum_sub_distrib,←sum_mul,X.mass,one_mul]
  rw [E,cap_eq_min]
  calc
    _ ≤ ∑ i, |X.p i*(f (X.x i)-f 0)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, 2*(X.p i*min (X.x i) 1) := by
      apply sum_le_sum
      intro i _
      rw [abs_mul,abs_of_nonneg (X.pp i)]
      have H := mul_le_mul_of_nonneg_left (point i) (X.pp i)
      nlinarith only [H]
    _ = _ := by rw [←mul_sum]

/-- The small-offer mean can escape to infinity, but it cannot remain in
any fixed bounded range at near-optimality. -/
theorem shoulder_lowest_tail {n : ℕ} (X : Law n) (T : ℝ) (hT : 1≤T) :
    0≤mu X-(∑ i,X.p i*(if T<X.x i then X.x i else 0)) ∧
    mu X-(∑ i,X.p i*(if T<X.x i then X.x i else 0))≤T*cap X 1 := by
  have point (i : Fin n) :
      0≤X.x i-(if T<X.x i then X.x i else 0) ∧
      X.x i-(if T<X.x i then X.x i else 0)≤T*min (X.x i) 1 := by
    by_cases H : T<X.x i
    · rw [if_pos H,sub_self]; exact ⟨le_rfl,mul_nonneg (by linarith) (le_min (X.xp i) zero_le_one)⟩
    · rw [if_neg H,sub_zero]
      constructor
      · exact X.xp i
      · rcases le_total (X.x i) 1 with q|q
        · rw [min_eq_left q]
          nlinarith only [mul_nonneg (show 0≤T-1 by linarith) (X.xp i)]
        · rw [min_eq_right q,mul_one]; exact le_of_not_gt H
  have L := sum_nonneg (s:=univ) (fun (i : Fin n) _ => mul_nonneg (X.pp i) (point i).1)
  have U := sum_le_sum (s:=univ) (fun (i : Fin n) _ => mul_le_mul_of_nonneg_left (point i).2 (X.pp i))
  simp only [mul_sub,sum_sub_distrib,mul_comm (X.p _) T,←mul_assoc] at L U
  simp only [mul_assoc,←mul_sum] at U
  unfold mu
  rw [cap_eq_min]
  exact ⟨L,U⟩

#print axioms shoulder_lowest_truncated
#print axioms shoulder_lowest_test
#print axioms shoulder_lowest_tail
end
end SharpIntervals
