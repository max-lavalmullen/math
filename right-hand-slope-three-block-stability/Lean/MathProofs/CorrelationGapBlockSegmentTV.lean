import MathProofs.CorrelationGapBlockSharpTV
namespace MathProofs.CorrelationGapBlockGridReduction
open Finset
noncomputable section
set_option maxHeartbeats 1500000

theorem finite_interval_constraints {I:Type*}[Fintype I]
    (lo hi D:ℝ)(A B:I→ℝ)(Hlh:lo ≤ hi)
    (H0:∀i,B i = 0→A i ≤ D)
    (Hplus:∀i,0 < B i→A i - D ≤ B i*hi)
    (Hminus:∀i,B i < 0→A i - D ≤ B i*lo)
    (Hpairs:∀i j,0 < B i→B j < 0→
      (-B j)*(A i - D)+B i*(A j - D)≤0):
    ∃t,lo ≤ t∧t ≤ hi∧∀i,A i - B i*t ≤ D:=by
  classical
  let f:Option I→ℝ:=fun x=>match x with
    | none=>lo
    | some i=>if 0 < B i then (A i - D)/B i else lo
  obtain ⟨j,_,hj⟩:=Finset.exists_max_image (Finset.univ:Finset (Option I)) f Finset.univ_nonempty
  let t:=f j
  have E:∀i:Option I,f i ≤ t:=fun i=>hj i (mem_univ i)
  have L:lo ≤ t:=E none
  have U:t ≤ hi:=by
    unfold t
    cases j with
    | none=>exact Hlh
    | some j=>
      simp only [f]
      split_ifs with h
      · exact (div_le_iff₀ h).2 (by simpa [mul_comm] using Hplus j h)
      · exact Hlh
  refine ⟨t,L,U,?_⟩
  intro i
  rcases lt_trichotomy 0 (B i) with h|h|h
  · have V:=E (some i)
    simp [f,h] at V
    have W: A i - D ≤ t*B i:=(div_le_iff₀ h).mp V
    linarith
  · have V:=H0 i h.symm
    rw [←h];linarith
  · have V:t ≤ (D - A i)/(-B i):=by
      have N:0 < -B i:=neg_pos.mpr h
      unfold t
      cases j with
      | none=>
        apply (le_div_iff₀ N).2
        have W:=Hminus i h
        linarith
      | some j=>
        simp only [f]
        split_ifs with h'
        · apply (div_le_div_iff₀ h' N).2
          have W:=Hpairs j i h' h
          nlinarith only [W]
        · apply (le_div_iff₀ N).2
          have W:=Hminus i h
          linarith
    have W: t*(-B i)≤D - A i:=(le_div_iff₀ (neg_pos.mpr h)).mp V
    linarith
#print axioms finite_interval_constraints

def segmentSign (b:Bool):ℝ:=if b then 1 else -1
def segmentSlope (b:Fin 5→ℝ)(σ:Fin 5→Bool):ℝ:=∑i,segmentSign (σ i)*b i
def segmentHeight (r a:Fin 5→ℝ)(σ:Fin 5→Bool):ℝ:=∑i,segmentSign (σ i)*(r i - a i)
theorem segment_abs_bound (lo hi D:ℝ)(r a b:Fin 5→ℝ)(Hlh:lo ≤ hi)
    (H0:∀σ:Fin 5→Bool,segmentSlope b σ = 0→segmentHeight r a σ ≤ D)
    (Hplus:∀σ:Fin 5→Bool,0 < segmentSlope b σ→segmentHeight r a σ - D ≤ segmentSlope b σ*hi)
    (Hminus:∀σ:Fin 5→Bool,segmentSlope b σ < 0→segmentHeight r a σ - D ≤ segmentSlope b σ*lo)
    (Hpairs:∀σ τ:Fin 5→Bool,0 < segmentSlope b σ→segmentSlope b τ < 0→
        (-segmentSlope b τ)*(segmentHeight r a σ - D)+segmentSlope b σ*(segmentHeight r a τ - D)≤0):
    ∃t,lo ≤ t∧t ≤ hi∧(∑i,|r i - (a i + b i*t)|)≤D:=by
  obtain ⟨t,L,U,H⟩:=finite_interval_constraints lo hi D (segmentHeight r a) (segmentSlope b) Hlh H0 Hplus Hminus Hpairs
  refine ⟨t,L,U,?_⟩
  classical
  let σ:Fin 5→Bool:=fun i=>decide (0 ≤ r i - (a i + b i*t))
  have E:∀i,segmentSign (σ i)*(r i - (a i + b i*t))=|r i - (a i + b i*t)|:=by
    intro i
    by_cases h:0 ≤ r i - (a i + b i*t)
    · simp only [σ,decide_eq_true h,segmentSign,if_true,one_mul,abs_of_nonneg h]
    · simp only [σ,decide_eq_false_iff_not.mpr h,segmentSign,if_false,neg_one_mul,abs_of_neg (lt_of_not_ge h)] <;> norm_num
  simp_rw [←E]
  have F:∑i,segmentSign (σ i)*(r i - (a i + b i*t))=segmentHeight r a σ - segmentSlope b σ*t:=by
    unfold segmentHeight segmentSlope
    rw [sum_mul,←sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    ring
  rw [F]
  exact H σ
#print axioms segment_abs_bound
end
end MathProofs.CorrelationGapBlockGridReduction
