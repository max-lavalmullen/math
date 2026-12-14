import MathProofs.SequentialCompactCoefficients

/-! Identification of the checked jet with derivatives of the actual coefficient functions. -/
open scoped Topology
open Filter
namespace MathProofs.SequentialRobustLearning
noncomputable section

def trueFiniteStrengthJet (T t : ℕ) (a : ℝ) (i : Fin 6) : ℝ :=
  ![localLogBaseline T t a, localLogTilt T t a,
    deriv (localLogBaseline T t) a, deriv (localLogTilt T t) a,
    deriv (deriv (localLogBaseline T t)) a, deriv (deriv (localLogTilt T t)) a] i

theorem trueFiniteStrengthJet_eq {T t : ℕ} {a : ℝ} (hT : 0 < T)
    (ha : |localAccuracy T a| < 1) (i : Fin 6) :
    trueFiniteStrengthJet T t a i = finiteStrengthJet T t a i := by
  have hball : ∀ᶠ b in 𝓝 a, |localAccuracy T b| < 1 := by
    have H : ContinuousAt (fun b ↦ |localAccuracy T b|) a := (localAccuracy_deriv T a).continuousAt.abs
    exact H.eventually (gt_mem_nhds ha)
  have hα : (deriv (localLogBaseline T t)) =ᶠ[𝓝 a] (fun b ↦ -timeRatio T t*b/localVariance T b) :=
    hball.mono fun _ hb ↦ (localLogBaseline_deriv hb).deriv
  have hβ : (deriv (localLogTilt T t)) =ᶠ[𝓝 a] (fun b ↦ Real.sqrt (timeRatio T t)/localVariance T b) :=
    hball.mono fun _ hb ↦ (localLogTilt_deriv hT hb).deriv
  fin_cases i <;> simp [trueFiniteStrengthJet,finiteStrengthJet]
  · simpa only [neg_mul] using (localLogBaseline_deriv (t := t) ha).deriv
  · exact (localLogTilt_deriv hT ha).deriv
  · simpa only [neg_mul] using ((localLogBaseline_deriv2 ha).congr_of_eventuallyEq hα).deriv
  · exact ((localLogTilt_deriv2 ha).congr_of_eventuallyEq hβ).deriv

def trueGaussianStrengthJet (a s : ℝ) (i : Fin 6) : ℝ :=
  let α : ℝ → ℝ := fun b ↦ -(b^2*s)/2
  let β : ℝ → ℝ := fun b ↦ b*Real.sqrt s
  ![α a, β a, deriv α a, deriv β a, deriv (deriv α) a, deriv (deriv β) a] i

theorem trueGaussianStrengthJet_eq (a s : ℝ) (i : Fin 6) :
    trueGaussianStrengthJet a s i = gaussianStrengthJet a s i := by
  have ha (b : ℝ) : HasDerivAt (fun c : ℝ ↦ -(c^2*s)/2) (-s*b) b := by
    convert ((((hasDerivAt_id b).pow 2).mul_const s).neg).div_const 2 using 1
    simp only [id_eq]
    ring
  have ha' : deriv (fun c : ℝ ↦ -(c^2*s)/2) = fun b ↦ -s*b := funext fun b ↦ (ha b).deriv
  fin_cases i <;> simp [trueGaussianStrengthJet,gaussianStrengthJet]
  · ring
  · rw [ha']
    simpa using ((hasDerivAt_id a).const_mul (-s)).deriv

theorem actualStrengthJet_uniform (A : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℕ in atTop, ∀ (t : ℕ) (a : ℝ), t ≤ T → |a| ≤ A →
      ∀ i : Fin 6, |trueFiniteStrengthJet T t a i -
        trueGaussianStrengthJet a (timeRatio T t) i| < ε := by
  filter_upwards [eventually_gt_atTop (0:ℕ),localAccuracy_uniform_small A zero_lt_one,
    finiteStrengthJet_uniform A hε] with T hT hA hJ t a ht ha i
  rw [trueFiniteStrengthJet_eq hT (hA a ha),trueGaussianStrengthJet_eq]
  exact hJ t a ht ha i

#print axioms actualStrengthJet_uniform
end
end MathProofs.SequentialRobustLearning
