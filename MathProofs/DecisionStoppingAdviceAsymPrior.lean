import MathProofs.DecisionStoppingAdviceAsymmetric
import MathProofs.DecisionStoppingAdvicePlateau
namespace DecisionStoppingAdvice
open Finset DecisionStoppingPathwiseTransfer
noncomputable section
variable {n m : ℕ}

def cappedGeo (r : ℝ) (d i : ℕ) : ℝ := r^(min d i)
def cappedSum (r : ℝ) (d N : ℕ) := ∑ i∈range N,cappedGeo r d i

theorem capped_sum_split (r : ℝ) (d t : ℕ) :
    cappedSum r d (d+t) = geoPrefix r d+(t:ℝ)*r^d := by
  unfold cappedSum geoPrefix
  rw [sum_range_add]
  congr 1
  · apply sum_congr rfl;intro i hi
    unfold cappedGeo;rw [Nat.min_eq_right (Nat.le_of_lt (mem_range.mp hi))]
  · simp [cappedGeo,Nat.min_eq_left (Nat.le_add_left _ _),nsmul_eq_mul]
    <;> ring

theorem capped_prefix_dual (r : ℝ) (R : 1 ≤ r) (d i : ℕ) :
    cappedGeo r d i-(r-1)*cappedSum r d i ≤ 1 := by
  induction i with
  | zero => simp [cappedGeo,cappedSum]
  | succ i IH =>
    have H : cappedGeo r d (i+1)≤r*cappedGeo r d i := by
      by_cases h : d ≤ i
      · simp [cappedGeo,Nat.min_eq_left h,Nat.min_eq_left (show d ≤ i+1 by omega)]
        nlinarith [pow_nonneg (by linarith : 0≤r) d]
      · have h' : i < d := by omega
        simp [cappedGeo,Nat.min_eq_right h'.le,Nat.min_eq_right (show i+1 ≤ d by omega),pow_succ,mul_comm]
    have E : cappedSum r d (i+1)=cappedSum r d i+cappedGeo r d i := by simp [cappedSum,sum_range_succ]
    rw [E]
    linarith

def cappedPrior (r : ℝ) (d : ℕ) (k : Fin (n+1)) : ℝ :=
  cappedGeo r d k.rev.val / cappedSum r d (n+1)

theorem capped_prior_cert (r : ℝ) (R : 1 ≤ r) (d : ℕ) (D : d ≤ n+1) :
    let Z := cappedSum r d (n+1)
    (0 < Z) ∧ (∀ k : Fin (n+1),0 ≤ cappedPrior r d k) ∧
    (∑ k : Fin (n+1),cappedPrior r d k)=1 ∧
    (∀ k : Fin (n+1),cappedPrior r d k≤r^d/Z) ∧
    (∀ l : Fin (n+1), cappedPrior r d l-(r-1)*tailMass (cappedPrior r d) l≤1/Z) := by
  dsimp
  have R0 : 0≤r := by linarith
  have P : 0 < cappedSum r d (n+1) := by
    unfold cappedSum
    have H : (1:ℝ) ≤ ∑ i∈range (n+1),cappedGeo r d i := by
      simpa [cappedGeo] using single_le_sum (f:=fun i=>cappedGeo r d i) (fun i _=>pow_nonneg R0 _) (show 0∈range (n+1) by simp)
    linarith
  refine ⟨P,fun k=>div_nonneg (pow_nonneg R0 _) P.le,?_,?_,?_⟩
  · unfold cappedPrior
    rw [←sum_div]
    have H : (∑ k : Fin (n+1), cappedGeo r d k.rev.val)=cappedSum r d (n+1) := by
      calc
        _ = ∑ k : Fin (n+1), cappedGeo r d k.val := Equiv.sum_comp Fin.revPerm (fun k : Fin (n+1)=>cappedGeo r d k.val)
        _ = _ := by rw [Fin.sum_univ_eq_sum_range];rfl
    rw [H,div_self P.ne']
  · intro k;unfold cappedPrior cappedGeo
    exact div_le_div_of_nonneg_right (pow_le_pow_right₀ R (Nat.min_le_left _ _)) P.le
  · intro l
    have E : tailMass (cappedPrior r d) l =
        cappedSum r d l.rev.val/cappedSum r d (n+1) := by
      unfold tailMass cappedPrior
      have H : (∑ k : Fin (n+1), if l<k then cappedGeo r d k.rev.val / cappedSum r d (n+1) else 0) =
        ∑ k : Fin (n+1), if k<l.rev then cappedGeo r d k.val/cappedSum r d (n+1) else 0 := by
        calc
          _ = ∑ k : Fin (n+1), if k.rev<l.rev then cappedGeo r d k.rev.val / cappedSum r d (n+1) else 0 := by simp [Fin.rev_lt_rev]
          _ = _ := Equiv.sum_comp Fin.revPerm (fun k => if k<l.rev then cappedGeo r d k.val/cappedSum r d (n+1) else 0)
      rw [H]
      change (∑ k : Fin (n+1), if k.val < l.rev.val then cappedGeo r d k.val/cappedSum r d (n+1) else 0) = _
      rw [Fin.sum_univ_eq_sum_range (fun k => if k<l.rev.val then cappedGeo r d k/cappedSum r d (n+1) else 0)]
      have Q : (∑ k∈range (n+1), if k<l.rev.val then cappedGeo r d k/cappedSum r d (n+1) else 0) =
          ∑ k∈range l.rev.val, cappedGeo r d k/cappedSum r d (n+1) := by
        symm
        calc
          _ = ∑ k∈range l.rev.val, if k<l.rev.val then cappedGeo r d k/cappedSum r d (n+1) else 0 := by
            apply sum_congr rfl;intro i hi;rw [if_pos (mem_range.mp hi)]
          _ = _ := sum_subset (range_subset.mpr l.rev.isLt.le) fun i _ hi=>by rw [if_neg (show ¬i<l.rev.val from fun h=>hi (mem_range.mpr h))]
      rw [Q,←sum_div];rfl
    rw [E]
    unfold cappedPrior
    have V := capped_prefix_dual r R d l.rev.val
    calc
      _ = (cappedGeo r d l.rev.val-(r-1)*cappedSum r d l.rev.val)/cappedSum r d (n+1) := by ring
      _ ≤ _ := div_le_div_of_nonneg_right V P.le

theorem plateau_dual_exact {U : Type*} [Fintype U] (r : ℝ) (R : 1 ≤ r)
    (d : ℕ) (D : d ≤ n-m) (MN : m ≤ n)
    (π : U → ℝ) (PN : ∀ z,0 ≤ π z) (PS : ∑ z,π z=1)
    (E : U → Fin (n+1) → Fin (m+1) → ℝ) (C : U → Fin (m+1) → Fin (n+1) → ℝ)
    (EN : ∀ u k z,0 ≤ E u k z) (ES : ∀ u k,∑ z,E u k z=1)
    (DN : ∀ u z j,0 ≤ C u z j) (DS : ∀ u z,∑ j,C u z j=1) :
    ∃ k, 1-plateauGain r (m+1) (n+1-d) d ≤ ∑ u,π u*privateRisk r 1 (E u) (C u) k := by
  have D' : d ≤ n+1 := by omega
  obtain ⟨P,QN,QS,QC,QH⟩ := capped_prior_cert (n:=n) r R d D'
  obtain ⟨k,hk⟩ := shared_asym_dual r (r^d/cappedSum r d (n+1)) (1/cappedSum r d (n+1)) R
    (div_nonneg (pow_nonneg (by linarith) _) P.le) (cappedPrior r d) QN QS QC QH π PN PS E C EN ES DN DS
  refine ⟨k,?_⟩
  have Z : cappedSum r d (n+1)=geoPrefix r d+((n+1-d:ℕ):ℝ)*r^d := by
    have K : d+(n+1-d)=n+1 := by omega
    conv_lhs => rw [←K]
    exact capped_sum_split r d (n+1-d)
  have G : (m:ℝ)*(r^d/cappedSum r d (n+1))+1/cappedSum r d (n+1) =
      plateauGain r (m+1) (n+1-d) d := by
    unfold plateauGain
    rw [Z];push_cast
    rw [show (m:ℝ)+1-1=(m:ℝ) by ring]
    rw [←mul_div_assoc,←add_div]
    congr 1
    ring
  rw [←G]
  exact hk

#print axioms capped_sum_split
#print axioms capped_prefix_dual
#print axioms capped_prior_cert
#print axioms plateau_dual_exact
end
end DecisionStoppingAdvice
