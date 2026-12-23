import MathProofs.CorrelationGapAlmostIndependentDimension
import MathProofs.ThreeWiseSharp.EvenTVBalance

namespace OddTVBranch
open scoped BigOperators
open Finset
open MathProofs.CorrelationGapAlmostIndependent
open MathProofs.CorrelationGapFinite (expect hit productLaw total weight)
noncomputable section

def residual (m : ℕ) (k : Fin (m+1)) (x : Fin (m+1) → ℝ) : Fin m→ℝ :=
  fun i => x (k.succAbove i)

def oddScore (m : ℕ) (k : Fin (m+1)) (x : Fin (m+1) → ℝ) : ℝ :=
  x k+(1-x k)*EvenTVBalance.fullScore univ (residual m k x)

theorem odd_best_union_score (m : ℕ) (hm : 1≤m) (ho : Odd (m+1))
    (x : Fin (m+1)→ℝ) (hx : ∀ i,0≤x i ∧ x i≤1) (hs : (∑ i,x i)≤1)
    (k : Fin (m+1)) (hk : ∀ i,x i≤x k) :
    ∃ q : Law (Fin (m+1)), IsAlmostIndependent x q ∧ expect q (hit univ)=oddScore m k x ∧
      ∀ p : Law (Fin (m+1)), IsAlmostIndependent x p → expect p (hit univ)≤expect q (hit univ) := by
  have hc : 1<Fintype.card (Fin (m+1)) := by simpa using (show 1<m+1 by omega)
  obtain ⟨T,q,hT,hmin,rfl,hq,hall⟩ := attaining_shift x hx hc
  refine ⟨_,hq,?_,fun p hp=>hall p hp univ⟩
  obtain ⟨hP,hQ,hZ⟩ := odd_atom_min_largest_missing x hx hs (by simpa) k hk
  have heq := le_antisymm (hmin _ hP) (hQ T hT)
  rw [expect_full_hit _ hq.1.mass]
  unfold ParityShift
  rw [parity_noneOn,mul_one,heq,hZ]
  have hnone : productLaw x noneOn=∏ i,(1-x i) := by simp [productLaw,weight,noneOn]
  have hcompl : (∏ i : Fin (m+1),(1-x i)) =
      (1-x k)*∏ i : Fin m,(1-residual m k x i) := by
    rw [Fin.prod_univ_succAbove _ k]
    rfl
  rw [hnone,hcompl]
  unfold oddScore EvenTVBalance.fullScore residual
  rw [product_succAbove]
  ring

theorem residual_sum (m : ℕ) (k : Fin (m+1)) (x : Fin (m+1)→ℝ) :
    ∑ i : Fin m,residual m k x i = (∑ i,x i)-x k := by
  rw [Fin.sum_univ_succAbove _ k]
  simp only [residual,add_sub_cancel_left]

theorem average_nondistinguished (m : ℕ) (hm : 4≤m) (k : Fin (m+1))
    (x : Fin (m+1)→ℝ) (hx : ∀ i,0≤x i ∧ x i≤1) (hs : (∑ i,x i)≤1)
    (A : Finset (Fin m)) (v : ℝ) (hv : (∑ i∈A,residual m k x i)=(A.card:ℝ)*v) :
    x k+(1-x k)*EvenTVBalance.fullScore univ
      (EvenTVBalance.constantOn A v (residual m k x))≤oddScore m k x := by
  have hm' : 4≤Fintype.card (Fin m) := by simpa
  have hx' : ∀ i,0≤residual m k x i ∧ residual m k x i≤1 := fun i=>hx _
  have hs' : (∑ i,residual m k x i)≤1 := by
    rw [residual_sum]
    linarith only [hs,(hx k).1]
  have H := EvenTVBalance.group_average_score hm' A v (residual m k x) hx' hs' hv
  exact add_le_add_left (mul_le_mul_of_nonneg_left H (sub_nonneg.mpr (hx k).2)) _

#print axioms odd_best_union_score
#print axioms average_nondistinguished
end
end OddTVBranch
