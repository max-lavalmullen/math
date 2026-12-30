import MathProofs.DecisionStoppingFiniteHistory
import Mathlib.Probability.ProbabilityMassFunction.Constructions
namespace DecisionStoppingGeneralPayoff
noncomputable section
open MeasureTheory Finset Set Filter
open scoped MeasureTheory ENNReal
variable {X H S A:Type*} [Fintype X] [Fintype H] [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
variable [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace H] [MeasurableSingletonClass H]

def finiteLaw (p:X→ℝ) (pn:∀ x,0≤p x) (pt:∑ x,p x=1):Measure X:=
  (PMF.ofFintype (fun x=>ENNReal.ofReal (p x))
    (by rw [←ENNReal.ofReal_sum_of_nonneg (fun x _=>pn x),pt];simp)).toMeasure

instance (p:X→ℝ) (pn:∀ x,0≤p x) (pt:∑ x,p x=1):IsProbabilityMeasure (finiteLaw p pn pt):=by
  unfold finiteLaw
  infer_instance

theorem finiteLaw_integral (p:X→ℝ) (pn:∀ x,0≤p x) (pt:∑ x,p x=1) (f:X→ℝ):
    (∫ x,f x ∂finiteLaw p pn pt)=∑ x,p x*f x:=by
  rw [integral_fintype f Integrable.of_finite]
  apply sum_congr rfl
  intro x _
  simp [finiteLaw,measureReal_def,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x),ENNReal.toReal_ofReal (pn x)]

def stateBasis (state:X→S) (s:S) (x:X):ℝ:=by
  classical
  exact if state x=s then 1 else 0

theorem stateBasis_reward (state:X→S) (u:S→A→ℝ) (a:A) (x:X):
    stateReward u (stateBasis state) a x=u (state x) a:=by
  classical
  simp [stateReward,stateBasis]

theorem finite_cap_prefix (μ:Measure X) [IsProbabilityMeasure μ]
    (L:ℝ) (LP:0<L) (M:S→ℝ) (u:S→A→ℝ) (state:X→S)
    (MN:∀ s,0≤M s ∧ M s≤1)
    (Loss:∀ s a,0≤M s-u s a ∧ M s-u s a≤1)
    (Cap:∀ p:S→ℝ,(∀ s,0≤p s)→(∑ s,p s)=1→∃ a,∑ s,p s*(M s-u s a)≤L)
    (F:Filtration ℕ (inferInstance:MeasurableSpace X)) (i:ℕ) (h:X→H)
    (FE:F i=MeasurableSpace.comap h inferInstance):
    let basis:=stateBasis state
    let v:=affinePrefix (μ:=μ) F univ (fun x=>∑ s,basis s x*M s-L) L
      (capReward L (fun s a=>M s-u s a) basis) i
    (∀ p:H→A,(∫ x,u (state x) (p (h x)) ∂μ)≤v) ∧
    ∃ p:H→A,(∫ x,u (state x) (p (h x)) ∂μ)=v:=by
  classical
  dsimp
  let b:=stateBasis state
  let r:=capReward L (fun s a=>M s-u s a) b
  let O:=(fun x=>∑ s,b s x*M s-L)
  let g: A→X→ℝ:=fun a=>μ[stateReward u b a|F i]
  let z: X→ℝ:=fun x=>μ[O|F i] x+L*menuProcess (μ:=μ) F univ r i x
  have N:∀ s,∀ᵐ x ∂μ,0≤b s x:=fun s=>Eventually.of_forall (fun x=>by unfold b stateBasis;split <;> norm_num)
  have T:∀ᵐ x ∂μ,∑ s,b s x=1:=Eventually.of_forall (by intro x; simp [b,stateBasis])
  have Q:=cap_state_prefix_real_max (μ:=μ) L LP M u b (fun _=>Integrable.of_finite) N T MN Loss Cap F i
  have E:∀ᵐ x ∂μ,(∀ a,g a x≤z x) ∧ (∃ a,g a x=z x):=Q
  have G:∀ a,Measurable[MeasurableSpace.comap h inferInstance] (g a):=by
    intro a
    rw [←FE]
    exact stronglyMeasurable_condExp.measurable
  obtain ⟨p,ph⟩:=finite_history_choice h g G
  have V:(∫ x,z x ∂μ)=affinePrefix (μ:=μ) F univ O L r i:=by
    unfold z affinePrefix
    rw [integral_add Integrable.of_finite Integrable.of_finite,integral_const_mul,integral_condExp (F.le i)]
  have I (q:H→A):(∫ x,u (state x) (q (h x)) ∂μ)=∫ x,g (q (h x)) x ∂μ:=by
    have K:=finite_history_integral μ h (FE ▸ F.le i) (stateReward u b) q
    rw [←FE] at K
    simpa only [g,b,stateBasis_reward] using K
  change (∀ q:H→A,(∫ x,u (state x) (q (h x)) ∂μ)≤affinePrefix (μ:=μ) F univ O L r i) ∧ _
  constructor
  · intro q
    rw [I q,←V]
    exact integral_mono_ae Integrable.of_finite Integrable.of_finite (E.mono fun x e=>e.1 _)
  · refine ⟨p,?_⟩
    change (∫ x,u (state x) (p (h x)) ∂μ)=affinePrefix (μ:=μ) F univ O L r i
    rw [I p,←V]
    apply integral_congr_ae
    filter_upwards [E] with x e
    obtain ⟨a,ha⟩:=e.2
    exact le_antisymm (e.1 _) (ha ▸ ph x a)

#print axioms finiteLaw_integral
#print axioms stateBasis_reward
#print axioms finite_cap_prefix
end
end DecisionStoppingGeneralPayoff
