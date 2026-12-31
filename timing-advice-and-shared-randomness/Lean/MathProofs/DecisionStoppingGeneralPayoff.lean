import MathProofs.DecisionStoppingTimingMeasureMean
import Mathlib.Probability.Martingale.Basic
namespace DecisionStoppingGeneralPayoff
noncomputable section
open MeasureTheory Filter Finset
open scoped MeasureTheory
variable {Ω A S:Type*} {m₀:MeasurableSpace Ω} {μ:Measure Ω} [IsProbabilityMeasure μ]

def menu (s:Finset A) (f:A→ℝ):ℝ:=s.fold max 0 f

theorem menu_nonneg (s:Finset A) (f:A→ℝ):0 ≤ menu s f:=by
  classical
  induction s using Finset.induction_on with
  |empty=>simp [menu]
  |insert a s ha ih=>rw [menu,fold_insert ha,←menu];exact ih.trans (le_max_right _ _)

theorem menu_le (s:Finset A) (f:A→ℝ) (b:ℝ) (B:0 ≤ b) (H:∀ a∈s,f a ≤ b):menu s f ≤ b:=by
  classical
  induction s using Finset.induction_on with
  |empty=>simpa [menu] using B
  |insert a s ha ih=>
    rw [menu,fold_insert ha,←menu]
    exact max_le (H a (mem_insert_self _ _)) (ih fun a ha=>H a (mem_insert_of_mem ha))

theorem le_menu (s:Finset A) (f:A→ℝ) (a:A) (H:a∈s):f a ≤ menu s f:=by
  classical
  induction s using Finset.induction_on with
  |empty=>simp at H
  |insert b s hb ih=>
    rw [menu,fold_insert hb,←menu]
    rcases mem_insert.mp H with rfl|U
    · exact le_max_left _ _
    · exact (ih U).trans (le_max_right _ _)

def menuProcess (F:Filtration ℕ m₀) (s:Finset A) (r:A→Ω→ℝ):ℕ→Ω→ℝ :=
  fun i x=>menu s (fun a=>μ[r a|F i] x)

theorem menu_submartingale (F:Filtration ℕ m₀) (s:Finset A) (r:A→Ω→ℝ):
    Submartingale (menuProcess (μ:=μ) F s r) F μ:=by
  classical
  induction s using Finset.induction_on with
  |empty=>
    have E:menuProcess (μ:=μ) F (∅:Finset A) r=fun _ _=>0:=by funext i x;simp [menuProcess,menu]
    rw [E]
    exact (martingale_const F μ (0:ℝ)).submartingale
  |insert a s ha ih=>
    have E:menuProcess (μ:=μ) F (insert a s) r=(fun i=>μ[r a|F i])⊔menuProcess (μ:=μ) F s r:=by
      funext i x
      unfold menuProcess menu
      rw [fold_insert ha]
      rfl
    rw [E]
    exact (martingale_condExp (r a) F μ).submartingale.sup ih

theorem menu_unit_bounds (F:Filtration ℕ m₀) (s:Finset A) (r:A→Ω→ℝ)
    (RI:∀ a,Integrable (r a) μ) (R:∀ a,∀ᵐ x ∂μ,r a x ≤ 1) (i:ℕ):
    ∀ᵐ x ∂μ,0 ≤ menuProcess (μ:=μ) F s r i x  ∧  menuProcess (μ:=μ) F s r i x ≤ 1:=by
  classical
  have C (a:A):∀ᵐ x ∂μ,μ[r a|F i] x ≤ 1:=by
    have E:=condExp_mono (RI a) (integrable_const (1:ℝ)) (R a) (m:=F i)
    rw [condExp_const (F.le i)] at E
    exact E
  have B:∀ᵐ x ∂μ,∀ a∈s,μ[r a|F i] x ≤ 1:=by
    induction s using Finset.induction_on with
    |empty=>simp
    |insert a s ha ih=>
      filter_upwards [C a,ih] with x hx hs
      intro b hb
      rcases mem_insert.mp hb with rfl|hb
      · exact hx
      · exact hs b hb
  filter_upwards [B] with x hx
  exact ⟨menu_nonneg _ _,menu_le _ _ 1 (by norm_num) hx⟩

/-- A general finite action comparison: actual policy chooses nonnegative
adapted integrable weights at each stage and action. Conditional payoff
max is an upper envelope, and stopped mass gives the structural bound. -/
theorem stage_menu_reward (F:Filtration ℕ m₀) (s:Finset A) (r:A→Ω→ℝ)
    (RI:∀ a,Integrable (r a) μ) (RB:∀ a,∀ᵐ x ∂μ,|r a x| ≤ 1)
    (i:ℕ) (w:A→Ω→ℝ) (WI:∀ a,Integrable (w a) μ)
    (WA:∀ a,StronglyMeasurable[F i] (w a))
    (WB:∀ a,∀ᵐ x ∂μ,0 ≤ w a x  ∧  w a x ≤ 1):
    (∑ a∈s,∫ x,w a x*r a x ∂μ)  ≤ 
    ∑ a∈s,∫ x,w a x*menuProcess (μ:=μ) F s r i x ∂μ:=by
  have HZ:=menu_unit_bounds F s r RI (fun a=>(RB a).mono fun x H=>(le_abs_self _).trans H) i
  apply sum_le_sum
  intro a ha
  have I:Integrable (fun x=>w a x*r a x) μ:=by
    apply Integrable.of_bound ((WI a).aestronglyMeasurable.mul (RI a).aestronglyMeasurable) 1
    filter_upwards [WB a,RB a] with x H B
    simp only [Pi.mul_apply,Real.norm_eq_abs,abs_mul,abs_of_nonneg H.1]
    exact (mul_le_mul_of_nonneg_right H.2 (abs_nonneg _)).trans (by simpa using B)
  have EQ:(∫ x,w a x*r a x ∂μ)=∫ x,w a x*μ[r a|F i] x ∂μ:=by
    rw [←integral_condExp (F.le i)]
    exact integral_congr_ae (condExp_mul_of_stronglyMeasurable_left (WA a) I (RI a))
  rw [EQ]
  have BI:∀ᵐ x ∂μ,|μ[r a|F i] x| ≤ 1:=by
    have L:=condExp_mono (m:=F i) (integrable_const (-1:ℝ)) (RI a) ((RB a).mono fun x H=>(abs_le.mp H).1)
    have U:=condExp_mono (m:=F i) (RI a) (integrable_const (1:ℝ)) ((RB a).mono fun x H=>(abs_le.mp H).2)
    rw [condExp_const (F.le i)] at L U
    filter_upwards [L,U] with x l u
    exact abs_le.mpr ⟨l,u⟩
  have I1:Integrable (fun x=>w a x*μ[r a|F i] x) μ:=by
    apply Integrable.of_bound ((WI a).aestronglyMeasurable.mul integrable_condExp.aestronglyMeasurable) 1
    filter_upwards [WB a,BI] with x H B
    simp only [Pi.mul_apply,Real.norm_eq_abs,abs_mul,abs_of_nonneg H.1]
    exact (mul_le_mul_of_nonneg_right H.2 (abs_nonneg _)).trans (by simpa using B)
  have I2:=DecisionStoppingDefect.MeasureDensity.unit_mul_integrable _ _ (WI a) ((menu_submartingale F s r).integrable i) (WB a) HZ
  apply integral_mono_ae I1 I2
  filter_upwards [WB a] with x H
  exact mul_le_mul_of_nonneg_left (le_menu s (fun b=>μ[r b|F i] x) a ha) H.1

#print axioms menu_submartingale
#print axioms stage_menu_reward
end
end DecisionStoppingGeneralPayoff
