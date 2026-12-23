import MathProofs.WassersteinLocalizedDQTest
import MathProofs.WassersteinTangentialEnergyAlgebra

/-! Caccioppoli inequality for a localized tangential difference quotient.
Its cancellation comes from the genuine Dirichlet test graph. -/
open Set Filter MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped Topology ContDiff InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean d
local notation "ℒ" => (volume : Measure E)
local notation "V" => (Lp E 2 ℒ)

theorem gradient_sq_cutoff {η : E → ℝ} (hs : ContDiff ℝ ∞ η) (x : E) :
    gradient (η^2) x = (2*η x) • gradient η x := by
  rw [pow_two,gradient_scalar_product (hs.differentiable (by simp) x)
    (hs.differentiable (by simp) x)]
  rw [← add_smul,← two_mul]

def graphDQGrad {G : Set E} (u : zeroDirichletGraph G) (p : E) (k : ℝ) (x : E) : E :=
  k • (u.val.2 (x+p)-u.val.2 x)

def graphDQValue {G : Set E} (u : zeroDirichletGraph G) (p : E) (k : ℝ) (x : E) : ℝ :=
  k * (u.val.1 (x+p)-u.val.1 x)

def graphDQCoeff (A : E → E →L[ℝ] E) (p : E) (k : ℝ) (x : E) :=
  k • (A (x+p)-A x)

set_option maxHeartbeats 1650000 in
theorem localized_dirichlet_DQ_energy {G S D : Set E} (u : zeroDirichletGraph G)
    (F : V) (A : E → E →L[ℝ] E) (flux : ⇑F =ᵐ[ℒ] fun x => A x (u.val.2 x))
    (weak : ∀ t : zeroDirichletGraph D, inner ℝ F t.val.2 = 0)
    (p : E) (k : ℝ) {η : E → ℝ} (hs : ContDiff ℝ ∞ η)
    {B N : ℝ} (B' : ∀ x, ‖(η^2) x‖ ≤ B) (N' : ∀ x, ‖gradient (η^2) x‖ ≤ N)
    (sub0 : G ∩ tsupport (η^2) ⊆ S)
    (sub1 : ((fun x => x+p) ⁻¹' G) ∩ tsupport (η^2) ⊆ S)
    (h0 : S ⊆ D) (h1 : (fun x => x-p) ⁻¹' S ⊆ D)
    {ell M K : ℝ} (hell : 0 < ell) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (elliptic : ∀ᵐ x ∂ℒ, ell*‖graphDQGrad u p k x‖^2 ≤
      inner ℝ (A (x+p) (graphDQGrad u p k x)) (graphDQGrad u p k x))
    (ab : ∀ᵐ x ∂ℒ, ‖A (x+p) (graphDQGrad u p k x)‖ ≤ M*‖graphDQGrad u p k x‖)
    (kb : ∀ᵐ x ∂ℒ, ‖graphDQCoeff A p k x (u.val.2 x)‖ ≤ K*‖u.val.2 x‖)
    (aI : Integrable (fun x => (η x)^2*‖graphDQGrad u p k x‖^2) ℒ)
    (bI : Integrable (fun x => (graphDQValue u p k x)^2*‖gradient η x‖^2) ℒ)
    (cI : Integrable (fun x => (η x)^2*‖u.val.2 x‖^2) ℒ) :
    ell/2*(∫ x, (η x)^2*‖graphDQGrad u p k x‖^2 ∂ℒ) ≤
      (4*M^2/ell+1)*(∫ x, (graphDQValue u p k x)^2*‖gradient η x‖^2 ∂ℒ) +
        (K^2/ell+K^2)*(∫ x, (η x)^2*‖u.val.2 x‖^2 ∂ℒ) := by
  let v := graphDQGrad u p k
  let z := graphDQValue u p k
  let J (x : E) := inner ℝ (A (x+p) (v x) + graphDQCoeff A p k x (u.val.2 x))
    ((η x)^2 • v x + (2*η x*z x) • gradient η x)
  let J' (x : E) := inner ℝ (k • (F (x+p)-F x))
    ((η^2) x • v x + z x • gradient (η^2) x)
  have Je : J' =ᵐ[ℒ] J := by
    have ht := (measurePreserving_add_right ℒ p).quasiMeasurePreserving.ae flux
    filter_upwards [ht,flux] with x hx hx'
    change F (x+p) = A (x+p) (u.val.2 (x+p)) at hx
    unfold J' J v z graphDQGrad graphDQValue graphDQCoeff
    rw [hx,hx',coefficient_DQ_product,gradient_sq_cutoff hs]
    simp only [Pi.pow_apply,smul_smul,mul_comm
      (k * (u.val.1 (x+p)-u.val.1 x)) (2*η x)]
  have hzero : (∫ x, J x ∂ℒ) = 0 :=
    (integral_congr_ae Je.symm).trans (localized_graph_DQ_cancellation u F weak p k
      (hs.pow 2) B' N' sub0 sub1 h0 h1)
  obtain ⟨t,_,he⟩ := localized_graph_DQ_test u p k (hs.pow 2) B' N' sub0 sub1
  let Y : V := Lp.compMeasurePreserving (fun x => x+p)
    (measurePreserving_add_right ℒ p) F
  have Yeq : ⇑Y =ᵐ[ℒ] fun x => F (x+p) :=
    Lp.coeFn_compMeasurePreserving F (measurePreserving_add_right ℒ p)
  have Ji : Integrable J ℒ := by
    refine (L2.integrable_inner (𝕜:=ℝ) (k • (Y-F)) t.val.2).congr ?_
    refine EventuallyEq.trans ?_ Je
    filter_upwards [he,Yeq,Lp.coeFn_sub Y F,Lp.coeFn_smul k (Y-F)] with x hx hy hd hk
    simp only [J',hk,hd,Pi.smul_apply,Pi.sub_apply,hy,v,z,graphDQGrad,graphDQValue]
    exact congrArg (inner ℝ (k • (F (x+p)-F x))) hx
  exact MathProofs.WassersteinTangentialEnergyAlgebra.tangential_energy_integral ℒ
    hell hM hK η z v (⇑u.val.2) (gradient η) (fun x => A (x+p) (v x))
    (fun x => graphDQCoeff A p k x (u.val.2 x)) elliptic ab kb aI bI cI Ji hzero

#print axioms localized_dirichlet_DQ_energy
end
end WassersteinHarmonicMapUniqueness
