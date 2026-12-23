import MathProofs.OrderValueTwoSure.TwoSureStage
namespace TwoSureSharp
open OrderValue
open scoped BigOperators
noncomputable section

private theorem excess_sum {n} (X : Law n) (t : ℝ) :
  stop X t-t=∑ i,X.p i*(max (X.x i) t-t) := by
  unfold stop
  simp only [mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,X.mass,one_mul]

theorem stop_lip_right_strict {n} (X : Law n) (s t : ℝ) (hst : s<t) (ht : t<stop X t) : stop X t<stop X s+(t-s) := by
  have H (u : ℝ) := excess_sum X u
  have mono (i : Fin n) : max (X.x i) t-t≤max (X.x i) s-s := by
    rcases le_total (X.x i) t with h|h
    · rw [max_eq_right h]; linarith only [le_max_right (X.x i) s]
    · rw [max_eq_left h,max_eq_left (hst.le.trans h)]; linarith only [hst]
  have ex : ∃ i : Fin n, 0<X.p i*(max (X.x i) t-t) := by
    by_contra! h
    have Q := Finset.sum_nonpos (fun i (_ : i∈Finset.univ) => h i)
    rw [←H t] at Q
    linarith only [Q,ht]
  obtain ⟨i,hi⟩ := ex
  have pi : 0<X.p i := by
    rcases (X.pp i).eq_or_lt with hz|hp
    · rw [←hz,zero_mul] at hi; exact (lt_irrefl _ hi).elim
    · exact hp
  have xi : t<X.x i := by
    by_contra! h; rw [max_eq_right h,sub_self,mul_zero] at hi; exact lt_irrefl _ hi
  have strict_i : X.p i*(max (X.x i) t-t)<X.p i*(max (X.x i) s-s) := by
    rw [max_eq_left xi.le,max_eq_left (hst.le.trans xi.le)]
    exact mul_lt_mul_of_pos_left (by linarith) pi
  have T : (∑ i,X.p i*(max (X.x i) t-t))<∑ i,X.p i*(max (X.x i) s-s) :=
    Finset.sum_lt_sum (fun j _=>mul_le_mul_of_nonneg_left (mono j) (X.pp j)) ⟨i,Finset.mem_univ _,strict_i⟩
  rw [←H t,←H s] at T
  linarith only [T]

#print axioms stop_lip_right_strict
end
end TwoSureSharp
