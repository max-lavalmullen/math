import MathProofs.SequentialHyperbolicRiskJet
import MathProofs.SequentialThirdStrength

/-! Chain and product rules for the actual real finite-strength integrand.
These identities retain the same fixed count forecast at all trial strengths. -/
namespace MathProofs.SequentialRobustLearning
noncomputable section
set_option maxHeartbeats 1400000

def expHypJet₀ (d A K : ℝ) : ℝ := Real.exp A * hypRisk d K
def expHypJet₁ (d A A₁ K K₁ : ℝ) : ℝ :=
  Real.exp A * (A₁*hypRisk d K + K₁*hypRisk₁ d K)
def expHypJet₂ (d A A₁ A₂ K K₁ K₂ : ℝ) : ℝ :=
  Real.exp A * ((A₁^2+A₂)*hypRisk d K + (2*A₁*K₁+K₂)*hypRisk₁ d K + K₁^2*hypRisk₂ d K)
def expHypJet₃ (d A A₁ A₂ A₃ K K₁ K₂ K₃ : ℝ) : ℝ :=
  Real.exp A * ((A₁^3+3*A₁*A₂+A₃)*hypRisk d K +
    (3*(A₁^2+A₂)*K₁+3*A₁*K₂+K₃)*hypRisk₁ d K +
    (3*A₁*K₁^2+3*K₁*K₂)*hypRisk₂ d K + K₁^3*hypRisk₃ d K)

theorem expHypJet₀_deriv {A A₁ K K₁ : ℝ → ℝ} {a : ℝ} (d : ℝ)
    (hA : HasDerivAt A (A₁ a) a) (hK : HasDerivAt K (K₁ a) a) :
    HasDerivAt (fun x ↦ expHypJet₀ d (A x) (K x))
      (expHypJet₁ d (A a) (A₁ a) (K a) (K₁ a)) a := by
  have H := hA.exp.mul ((hypRisk_deriv d (K a)).comp a hK)
  convert H using 1
  simp only [expHypJet₁,Function.comp_apply]
  ring

theorem expHypJet₁_deriv {A A₁ A₂ K K₁ K₂ : ℝ → ℝ} {a : ℝ} (d : ℝ)
    (hA : HasDerivAt A (A₁ a) a) (hA₁ : HasDerivAt A₁ (A₂ a) a)
    (hK : HasDerivAt K (K₁ a) a) (hK₁ : HasDerivAt K₁ (K₂ a) a) :
    HasDerivAt (fun x ↦ expHypJet₁ d (A x) (A₁ x) (K x) (K₁ x))
      (expHypJet₂ d (A a) (A₁ a) (A₂ a) (K a) (K₁ a) (K₂ a)) a := by
  have G := hA₁.mul ((hypRisk_deriv d (K a)).comp a hK)
  have H := hK₁.mul ((hypRisk₁_deriv d (K a)).comp a hK)
  convert hA.exp.mul (G.add H) using 1
  simp only [expHypJet₂,Function.comp_apply,Pi.add_apply,Pi.mul_apply]
  ring

theorem expHypJet₂_deriv {A A₁ A₂ A₃ K K₁ K₂ K₃ : ℝ → ℝ} {a : ℝ} (d : ℝ)
    (hA : HasDerivAt A (A₁ a) a) (hA₁ : HasDerivAt A₁ (A₂ a) a) (hA₂ : HasDerivAt A₂ (A₃ a) a)
    (hK : HasDerivAt K (K₁ a) a) (hK₁ : HasDerivAt K₁ (K₂ a) a) (hK₂ : HasDerivAt K₂ (K₃ a) a) :
    HasDerivAt (fun x ↦ expHypJet₂ d (A x) (A₁ x) (A₂ x) (K x) (K₁ x) (K₂ x))
      (expHypJet₃ d (A a) (A₁ a) (A₂ a) (A₃ a) (K a) (K₁ a) (K₂ a) (K₃ a)) a := by
  have G₀ := ((hA₁.pow 2).add hA₂).mul ((hypRisk_deriv d (K a)).comp a hK)
  have G₁ := (((hA₁.const_mul 2).mul hK₁).add hK₂).mul ((hypRisk₁_deriv d (K a)).comp a hK)
  have G₂ := (hK₁.pow 2).mul ((hypRisk₂_deriv d (K a)).comp a hK)
  convert hA.exp.mul ((G₀.add G₁).add G₂) using 1
  simp only [expHypJet₃,Function.comp_apply,Pi.add_apply,Pi.mul_apply,Pi.pow_apply,Nat.reduceSub,Nat.cast_ofNat]
  ring

def α₁ (T t : ℕ) (a : ℝ) := -timeRatio T t*a/localVariance T a
def α₂ (T t : ℕ) (a : ℝ) := -timeRatio T t*(1+a^2/(T:ℝ))/(localVariance T a)^2
def α₃ (T t : ℕ) (a : ℝ) := -timeRatio T t*(2*a/(T:ℝ))*(3+a^2/(T:ℝ))/(localVariance T a)^3
def β₁ (T t : ℕ) (a : ℝ) := Real.sqrt (timeRatio T t)/localVariance T a
def β₂ (T t : ℕ) (a : ℝ) := Real.sqrt (timeRatio T t)*(2*a/(T:ℝ))/(localVariance T a)^2
def β₃ (T t : ℕ) (a : ℝ) := Real.sqrt (timeRatio T t)*(2/(T:ℝ))*(1+3*a^2/(T:ℝ))/(localVariance T a)^3

def localRiskIntegrand₁ (T t : ℕ) (a z d : ℝ) : ℝ :=
  expHypJet₁ d (localLogBaseline T t a) (α₁ T t a) (localLogTilt T t a*z) (β₁ T t a*z)
def localRiskIntegrand₂ (T t : ℕ) (a z d : ℝ) : ℝ :=
  expHypJet₂ d (localLogBaseline T t a) (α₁ T t a) (α₂ T t a)
    (localLogTilt T t a*z) (β₁ T t a*z) (β₂ T t a*z)
def localRiskIntegrand₃ (T t : ℕ) (a z d : ℝ) : ℝ :=
  expHypJet₃ d (localLogBaseline T t a) (α₁ T t a) (α₂ T t a) (α₃ T t a)
    (localLogTilt T t a*z) (β₁ T t a*z) (β₂ T t a*z) (β₃ T t a*z)

theorem localRiskIntegrand_jet₁ {T t : ℕ} {a : ℝ} (hT : 0 < T)
    (ha : |localAccuracy T a| < 1) (z d : ℝ) :
    HasDerivAt (fun x ↦ localRiskIntegrand T t x z d) (localRiskIntegrand₁ T t a z d) a := by
  simp_rw [localRiskIntegrand_eq_hypRisk]
  exact expHypJet₀_deriv (A := localLogBaseline T t) (A₁ := α₁ T t)
    (K := fun x ↦ localLogTilt T t x*z) (K₁ := fun x ↦ β₁ T t x*z) d (localLogBaseline_deriv (t := t) ha) ((localLogTilt_deriv (t := t) hT ha).mul_const z)

theorem localRiskIntegrand_jet₂ {T t : ℕ} {a : ℝ} (hT : 0 < T)
    (ha : |localAccuracy T a| < 1) (z d : ℝ) :
    HasDerivAt (fun x ↦ localRiskIntegrand₁ T t x z d) (localRiskIntegrand₂ T t a z d) a :=
  expHypJet₁_deriv (A := localLogBaseline T t) (A₁ := α₁ T t)
    (K := fun x ↦ localLogTilt T t x*z) (K₁ := fun x ↦ β₁ T t x*z)
    (A₂ := α₂ T t) (K₂ := fun x ↦ β₂ T t x*z) d (localLogBaseline_deriv (t := t) ha) (localLogBaseline_deriv2 (t := t) ha)
    ((localLogTilt_deriv (t := t) hT ha).mul_const z) ((localLogTilt_deriv2 (t := t) ha).mul_const z)

theorem localRiskIntegrand_jet₃ {T t : ℕ} {a : ℝ} (hT : 0 < T)
    (ha : |localAccuracy T a| < 1) (z d : ℝ) :
    HasDerivAt (fun x ↦ localRiskIntegrand₂ T t x z d) (localRiskIntegrand₃ T t a z d) a :=
  expHypJet₂_deriv (A := localLogBaseline T t) (A₁ := α₁ T t)
    (K := fun x ↦ localLogTilt T t x*z) (K₁ := fun x ↦ β₁ T t x*z)
    (A₂ := α₂ T t) (K₂ := fun x ↦ β₂ T t x*z) (A₃ := α₃ T t) (K₃ := fun x ↦ β₃ T t x*z) d (localLogBaseline_deriv (t := t) ha) (localLogBaseline_deriv2 (t := t) ha) (localLogBaseline_deriv3 (t := t) ha)
    ((localLogTilt_deriv (t := t) hT ha).mul_const z) ((localLogTilt_deriv2 (t := t) ha).mul_const z)
    ((localLogTilt_deriv3 (t := t) ha).mul_const z)

#print axioms localRiskIntegrand_jet₁
#print axioms localRiskIntegrand_jet₂
#print axioms localRiskIntegrand_jet₃
end
end MathProofs.SequentialRobustLearning
