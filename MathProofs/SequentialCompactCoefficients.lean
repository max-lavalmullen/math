import MathProofs.SequentialLocalCoefficientDerivatives
import Mathlib.Topology.UniformSpace.HeineCantor

/-! Compact-uniform control of the strength jet, including at zero. -/
open scoped Topology Uniformity
open Filter Set
namespace MathProofs.SequentialRobustLearning
noncomputable section

theorem localAccuracy_uniform_small (A : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℕ in atTop, ∀ a : ℝ, |a| ≤ A → |localAccuracy T a| < ε := by
  have H := Metric.tendsto_nhds.mp (localAccuracy_tendsto_zero
    (tendsto_const_nhds (x := A) : Tendsto (fun _ : ℕ ↦ A) atTop (𝓝 A))) ε hε
  filter_upwards [H] with T hT a ha
  rw [Real.dist_eq, sub_zero] at hT
  rw [localAccuracy, abs_div,abs_of_nonneg (Real.sqrt_nonneg _)] at hT ⊢
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right (ha.trans (le_abs_self A)) (Real.sqrt_nonneg _)) hT

def timeStrengthJet (i : Fin 6) (p : (ℝ × ℝ) × ℝ) : ℝ :=
  let a := p.1.1
  let s := p.1.2
  let u := p.2
  let x := a*u
  ![s*a^2/2*logStep (x^2), a*Real.sqrt s*atanhStep x,
    -s*a/(1-x^2), Real.sqrt s/(1-x^2),
    -s*(1+x^2)/(1-x^2)^2, Real.sqrt s*(2*a*u^2)/(1-x^2)^2] i

theorem timeStrengthJet_continuousAt (i : Fin 6) (p : ℝ × ℝ) :
    ContinuousAt (timeStrengthJet i) (p,0) := by
  have ha : ContinuousAt (fun q : (ℝ × ℝ) × ℝ ↦ q.1.1) (p,0) := by fun_prop
  have hs : ContinuousAt (fun q : (ℝ × ℝ) × ℝ ↦ q.1.2) (p,0) := by fun_prop
  have hu : ContinuousAt (fun q : (ℝ × ℝ) × ℝ ↦ q.2) (p,0) := by fun_prop
  have hsq := (ha.mul hu).pow 2
  have hlog : ContinuousAt (fun q : (ℝ × ℝ) × ℝ ↦ logStep ((q.1.1*q.2)^2)) (p,0) := by
    apply ContinuousAt.comp (f := fun q : (ℝ × ℝ) × ℝ ↦ (q.1.1*q.2)^2) (g := logStep) _ hsq
    simpa using logStep_continuousAt_zero
  have hlag : ContinuousAt (fun q : (ℝ × ℝ) × ℝ ↦ atanhStep (q.1.1*q.2)) (p,0) := by
    apply ContinuousAt.comp (f := fun q : (ℝ × ℝ) × ℝ ↦ q.1.1*q.2) (g := atanhStep) _ (ha.mul hu)
    simpa using atanhStep_continuousAt_zero
  have hS : ContinuousAt (fun q : (ℝ × ℝ) × ℝ ↦ Real.sqrt q.1.2) (p,0) := by fun_prop
  have h1 : ContinuousAt (fun _ : (ℝ × ℝ) × ℝ ↦ (1:ℝ)) (p,0) := continuousAt_const
  have hv := h1.sub hsq
  have hne : (1:ℝ)-(p.1*(0:ℝ))^2 ≠ 0 := by simp
  have hp : ((1:ℝ)-(p.1*(0:ℝ))^2)^2 ≠ 0 := pow_ne_zero 2 hne
  unfold timeStrengthJet
  fin_cases i <;> simp
  · exact ((hs.mul (ha.pow 2)).div_const 2).mul hlog
  · exact (ha.mul hS).mul hlag
  · simpa only [neg_mul] using (hs.neg.mul ha).div hv hne
  · exact hS.div hv hne
  · simpa only [neg_mul] using (hs.neg.mul (h1.add hsq)).div (hv.pow 2) hp
  · exact (hS.mul ((ha.const_mul 2).mul (hu.pow 2))).div (hv.pow 2) hp

theorem timeStrengthJet_uniform (A : ℝ) (i : Fin 6) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℕ in atTop, ∀ a s : ℝ, |a| ≤ A → 0 ≤ s → s ≤ 1 →
      |timeStrengthJet i ((a,s),localAccuracy T 1)-timeStrengthJet i ((a,s),0)| < ε := by
  -- The perturbation is independent of the strength. Use the same compact
  -- uniformity argument with a separate, bounded, third input.
  let K : Set ((ℝ × ℝ) × ℝ) := (Icc (-A) A ×ˢ Icc 0 1) ×ˢ {0}
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).prod isCompact_singleton
  have hC : ∀ p ∈ K, ContinuousAt (timeStrengthJet i) p := by
    rintro ⟨p,v⟩ hp
    have hv : v = 0 := hp.2
    subst v
    exact timeStrengthJet_continuousAt i p
  have hs : {p : ℝ × ℝ | dist p.1 p.2 < ε} ∈ 𝓤 ℝ :=
    Metric.mem_uniformity_dist.2 ⟨ε,hε,fun _ _ h ↦ h⟩
  obtain ⟨δ,hδ,hclose⟩ :=
    Metric.mem_uniformity_dist.1 (hK.uniformContinuousAt_of_continuousAt _ hC hs)
  filter_upwards [localAccuracy_uniform_small 1 hδ] with T hT a s ha hs0 hs1
  have hP : ((a,s), (0:ℝ)) ∈ K := ⟨⟨abs_le.mp ha,⟨hs0,hs1⟩⟩,rfl⟩
  have hD : dist (((a,s), (0:ℝ))) ((a,s),localAccuracy T 1) < δ := by
    rw [dist_prod_same_left,dist_comm,Real.dist_eq,sub_zero]
    exact hT 1 (by norm_num)
  have H := hclose hD hP
  simpa [Real.dist_eq, abs_sub_comm] using H

def finiteStrengthJet (T t : ℕ) (a : ℝ) (i : Fin 6) : ℝ :=
  let s := timeRatio T t
  let v := localVariance T a
  ![localLogBaseline T t a, localLogTilt T t a, -s*a/v, Real.sqrt s/v,
    -s*(1+a^2/(T:ℝ))/v^2, Real.sqrt s*(2*a/(T:ℝ))/v^2] i

def gaussianStrengthJet (a s : ℝ) (i : Fin 6) : ℝ :=
  ![-(a^2*s)/2, a*Real.sqrt s, -s*a, Real.sqrt s, -s, 0] i

theorem timeStrengthJet_atZero (i : Fin 6) (a s : ℝ) :
    timeStrengthJet i ((a,s),0) = gaussianStrengthJet a s i := by
  have hL : logStep 0 = -1 := by simp [logStep]
  have hA : atanhStep 0 = 1 := by simp [atanhStep]
  fin_cases i <;> simp [timeStrengthJet,gaussianStrengthJet,hL,hA]
  all_goals ring

theorem timeStrengthJet_atFinite (i : Fin 6) {T : ℕ} (hT : T ≠ 0) (t : ℕ) (a : ℝ) :
    timeStrengthJet i ((a,timeRatio T t),localAccuracy T 1) = finiteStrengthJet T t a i := by
  have hX : a*localAccuracy T 1 = localAccuracy T a := by simp [localAccuracy,div_eq_mul_inv]
  have hXsq : (localAccuracy T a)^2 = a^2/(T:ℝ) := by
    rw [localAccuracy,div_pow,Real.sq_sqrt (by positivity)]
  have hU : (localAccuracy T 1)^2 = 1/(T:ℝ) := by
    rw [localAccuracy,div_pow,Real.sq_sqrt (by positivity),one_pow]
  fin_cases i <;> simp [timeStrengthJet,finiteStrengthJet, hX]
  · simpa [timeRatio] using (localLogBaseline_eq hT t a).symm
  · simpa [timeRatio] using (localLogTilt_eq hT t a).symm
  · rw [localVariance_eq]
  · rw [localVariance_eq]
  · rw [localVariance_eq,hXsq]
  · rw [localVariance_eq,hU]; ring

/-- Uniform convergence through second strength derivatives on the whole time
mesh and every bounded strength interval. Component order: α, β, α′, β′, α″, β″. -/
theorem finiteStrengthJet_uniform (A : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℕ in atTop, ∀ (t : ℕ) (a : ℝ), t ≤ T → |a| ≤ A →
      ∀ i : Fin 6, |finiteStrengthJet T t a i -
        gaussianStrengthJet a (timeRatio T t) i| < ε := by
  have hAll := Filter.eventually_all.2 (fun i : Fin 6 ↦ timeStrengthJet_uniform A i hε)
  filter_upwards [eventually_gt_atTop (0:ℕ), hAll] with T hT hJ t a ht ha i
  have hR : (0:ℝ) < (T:ℝ) := by exact_mod_cast hT
  have ht' : (t:ℝ) ≤ (T:ℝ) := by exact_mod_cast ht
  have hs : timeRatio T t ≤ 1 := (div_le_one hR).2 ht'
  simpa only [timeStrengthJet_atFinite i hT.ne',timeStrengthJet_atZero] using
    hJ i a (timeRatio T t) ha (by unfold timeRatio; positivity) hs

#print axioms finiteStrengthJet_uniform
#print axioms localAccuracy_uniform_small
#print axioms timeStrengthJet_uniform
end
end MathProofs.SequentialRobustLearning
