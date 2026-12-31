import MathProofs.DecisionStoppingErasedLowBook
namespace DecisionStoppingErasedAdvice
open Finset DecisionStoppingAdvice DecisionStoppingPathwiseTransfer
noncomputable section
variable {m l : ℕ}

def lowTailWeight (r p : ℝ) (m l : ℕ) (i : Fin (l+1)) :=
  tailEffective r p m (l+1) i.val/(1-earlyTotal r p m (l+1))
def lowMarkWeight (r p : ℝ) (m l : ℕ) (j : Option (Fin m)) : ℝ :=
  match j with
  | none => 1-earlyTotal r p m (l+1)/(1-p)
  | some k => earlyEffective r p m (l+1) k.val/(1-p)

theorem lowWeight_laws (r p : ℝ) (R : 1 ≤ r) (P : 0 ≤ p) (PU : p < 1)
    (H : p*geoPrefix r (l+1)≤1) :
    (∀ i,0≤lowTailWeight r p m l i) ∧ (∑ i,lowTailWeight r p m l i=1) ∧
    (∀ j,0≤lowMarkWeight r p m l j) ∧ (∑ j,lowMarkWeight r p m l j=1) := by
  obtain ⟨G,GP,A,AE,A1,T⟩ := low_gain_properties r p R P PU m (l+1) (by omega) H
  have D : 0 < 1-earlyTotal r p m (l+1) := by linarith
  have EP : 0 < 1-p := by linarith
  have W (i : ℕ) : 0 ≤ earlyEffective r p m (l+1) i := mul_nonneg (sub_nonneg.mpr GP) (pow_nonneg (by linarith) _)
  refine ⟨fun i=>div_nonneg ?_ D.le,?_,?_,?_⟩
  · unfold tailEffective maxCum
    exact add_nonneg G.le (mul_nonneg (by linarith) (add_nonneg (mul_nonneg (pow_nonneg (by linarith) _) A) (mul_nonneg G.le (geoPrefix_nonneg r (by linarith) _))))
  · unfold lowTailWeight
    rw [←sum_div,Fin.sum_univ_eq_sum_range (fun i=>tailEffective r p m (l+1) i),tailEffective_sum,maxCum]
    apply (div_eq_iff D.ne').2
    linarith only [T]
  · intro j;cases j with
    | none =>
      unfold lowMarkWeight
      rw [sub_nonneg,div_le_iff₀ EP]
      simpa using AE
    | some k => exact div_nonneg (W _) EP.le
  · rw [Fintype.sum_option]
    simp only [lowMarkWeight]
    rw [←sum_div,Fin.sum_univ_eq_sum_range (fun i=>earlyEffective r p m (l+1) i),earlyEffective_sum]
    ring

theorem lowWeight_prefix (r p : ℝ) (i : Fin (l+1)) :
    (∑ j : Fin (l+1),lowTailWeight r p m l j*(if j.val < i.val then 1 else 0)) =
      (∑ j∈range i.val,tailEffective r p m (l+1) j)/(1-earlyTotal r p m (l+1)) := by
  unfold lowTailWeight
  simp_rw [mul_ite,mul_one,mul_zero]
  rw [Fin.sum_univ_eq_sum_range (fun j=>if j < i.val then tailEffective r p m (l+1) j/(1-earlyTotal r p m (l+1)) else 0)]
  rw [sum_div]
  symm
  calc
    _ = ∑ j∈range i.val,if j < i.val then tailEffective r p m (l+1) j/(1-earlyTotal r p m (l+1)) else 0 := by
      apply sum_congr rfl; intro j hj; rw [if_pos (mem_range.mp hj)]
    _ = _ := sum_subset (range_subset.mpr i.isLt.le) fun j _ hj=>if_neg (fun h=>hj (mem_range.mpr h))

theorem markWeight_prefix (r p : ℝ) (k : Fin m) :
    (∑ j : Fin m,lowMarkWeight r p m l (some j)*(if j.val < k.val then 1 else 0)) =
      (∑ j∈range k.val,earlyEffective r p m (l+1) j)/(1-p) := by
  simp only [lowMarkWeight,mul_ite,mul_one,mul_zero]
  rw [Fin.sum_univ_eq_sum_range (fun j=>if j < k.val then earlyEffective r p m (l+1) j/(1-p) else 0)]
  rw [sum_div]
  symm
  calc
    _ = ∑ j∈range k.val,if j < k.val then earlyEffective r p m (l+1) j/(1-p) else 0 := by
      apply sum_congr rfl; intro j hj; rw [if_pos (mem_range.mp hj)]
    _ = _ := sum_subset (range_subset.mpr k.isLt.le) fun j _ hj=>if_neg (fun h=>hj (mem_range.mpr h))

#print axioms lowWeight_laws
#print axioms lowWeight_prefix
#print axioms markWeight_prefix
end
end DecisionStoppingErasedAdvice
