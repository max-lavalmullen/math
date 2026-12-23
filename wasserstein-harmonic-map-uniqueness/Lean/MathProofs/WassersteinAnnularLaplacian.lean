import MathProofs.WassersteinAnnularProfile
import MathProofs.WassersteinRadialKernelSupport

/-! A single inverse power gives a superharmonic radial barrier in every
positive dimension; no logarithmic two-dimensional case is needed. -/
open Set Filter Metric InnerProductSpace
open scoped ContDiff InnerProductSpace Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean d

set_option maxHeartbeats 1000000 in
theorem laplacian_radial_normSq {F G : ℝ → ℝ} {x : E} {u : ℝ}
    (hF : ∀ᶠ t in 𝓝 (‖x‖^2), HasDerivAt F (G t) t)
    (hG : HasDerivAt G u (‖x‖^2)) :
    Δ (fun y : E ↦ F (‖y‖^2)) x = 2*(d:ℝ)*G (‖x‖^2) + 4*‖x‖^2*u := by
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  let S (y : E) : ℝ := ‖y‖^2
  let J : E →L[ℝ] (E →L[ℝ] ℝ) := innerSL ℝ
  let f (y : E) := F (S y)
  let g (y : E) := G (S y)
  have hS (y : E) : HasFDerivAt S (2 • J y) y := (hasStrictFDerivAt_norm_sq y).hasFDerivAt
  have hfs : fderiv ℝ f =ᶠ[𝓝 x] (fun y ↦ (2*g y) • J y) := by
    filter_upwards [(hS x).continuousAt.tendsto.eventually hF] with y hy
    have B := hy.hasFDerivAt.comp y (hS y)
    rw [show f = F ∘ S from rfl,B.fderiv]
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.one_apply,nsmul_eq_mul]
    change (2 * J y v) * g y = (2*g y) * J y v
    ring
  have hg : HasFDerivAt g ((ContinuousLinearMap.id ℝ ℝ).smulRight u ∘L (2 • J x)) x :=
    hG.hasFDerivAt.comp x (hS x)
  have hg2 := hg.const_smul (2:ℝ)
  have H := (hg2.smul J.hasFDerivAt).congr_of_eventuallyEq hfs
  change Δ f x = _
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f e]
  have row (i : Fin d) : iteratedFDeriv ℝ 2 f x ![e i,e i] =
      4*u*(x i)^2 + 2*g x := by
    rw [iteratedFDeriv_two_apply,H.fderiv]
    have hi : J x (e i) = x i := by
      exact EuclideanSpace.inner_basisFun_real (Fin d) x i
    have he : J (e i) (e i) = 1 := by
      change inner ℝ (e i) (e i) = 1
      rw [real_inner_self_eq_norm_sq,e.orthonormal.norm_eq_one,one_pow]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply,smul_eq_mul,Matrix.cons_val_zero,Matrix.cons_val_one,
      Pi.smul_apply,nsmul_eq_mul,hi,he,mul_one]
    ring
  simp_rw [row]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have norm : (∑ i : Fin d, (x i)^2) = ‖x‖^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [sq_abs]
  rw [norm]
  dsimp [g,S]
  ring

private theorem annular_affine_inverse_power {m : ℕ} {a b s : ℝ} :
    annularProfile m a b s =
    (1-(a/b)^m)⁻¹ - (a^m/(1-(a/b)^m)) * s ^ (-(m : ℤ)) := by
  rw [annularProfile,div_pow,zpow_neg,zpow_natCast,div_eq_mul_inv,sub_mul,one_mul,
    div_eq_mul_inv (a^m)]
  ring

set_option maxHeartbeats 1000000 in
theorem inversePowerBarrier_laplacian_nonpos {m : ℕ} (hm : d ≤ m)
    {θ r : ℝ} (hθ : 0 < θ) (θmax : θ ≤ 1/16) (hr : 0 < r)
    {z x : E} (hx : x ≠ z) :
    Δ (inversePowerBarrier m θ r z) x ≤ 0 := by
  by_cases h0 : m = 0
  · subst m
    have e : inversePowerBarrier 0 θ r z = fun _ : E ↦ 0 := by
      funext y
      simp [inversePowerBarrier,annularProfile]
    rw [e,laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
    simp [iteratedFDeriv_const_of_ne (by decide : (2:ℕ) ≠ 0)]
  let a := θ^2
  let b : ℝ := (3/8)^2
  let C := (1-(a/b)^m)⁻¹
  let K := (a*r^2)^m / (1-(a/b)^m)
  let p : ℤ := -(m:ℤ)
  let F (s : ℝ) := C - K*s^p
  let G (s : ℝ) := (-K*(p:ℝ))*s^(p-1)
  have a0 : 0 < a := by dsimp [a]; positivity
  have ab : a < b := pow_lt_pow_left₀ (show θ < 3/8 by linarith) hθ.le (by decide)
  have K0 : 0 ≤ K := div_nonneg (pow_nonneg (mul_nonneg a0.le (sq_nonneg _)) _) (annularProfile_denom_pos h0 a0 ab).le
  have e : inversePowerBarrier m θ r z = fun y ↦ F (‖y-z‖^2) := by
    funext y
    change annularProfile m a b ((dist y z/r)^2) = _
    rw [annular_affine_inverse_power,dist_eq_norm]
    unfold F C K p
    rw [zpow_neg,zpow_neg,zpow_natCast,zpow_natCast,div_pow,div_pow,
      div_pow (‖y-z‖^2) (r^2),mul_pow,inv_div]
    simp only [div_eq_mul_inv]
    ring
  rw [e,laplacian_translated_test (fun y : E ↦ F (‖y‖^2)) z x]
  let s := ‖x-z‖^2
  have s0 : 0 < s := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hx)) 2
  have eF : ∀ᶠ t in 𝓝 s, HasDerivAt F (G t) t := by
    filter_upwards [(isOpen_ne.mem_nhds s0.ne')] with t ht
    have h := (hasDerivAt_const t C).sub ((hasDerivAt_zpow p t (Or.inl ht)).const_mul K)
    convert h using 1
    simp only [G]
    ring
  have eG : HasDerivAt G ((-K*(p:ℝ))*((p-1:ℤ):ℝ)*s^(p-2)) s := by
    have h := (hasDerivAt_zpow (p-1) s (Or.inl s0.ne')).const_mul (-K*(p:ℝ))
    convert h using 1
    have h' : p-1-1 = p-2 := by omega
    rw [h']
    ring
  rw [laplacian_radial_normSq eF eG]
  change 2*(d:ℝ)*G s + 4*s*((-K*(p:ℝ))*((p-1:ℤ):ℝ)*s^(p-2)) ≤ 0
  have S : s*s^(p-2) = s^(p-1) := by
    nth_rw 1 [← zpow_one s, ← zpow_add₀ s0.ne']
    congr 1
    omega
  have eq : 2*(d:ℝ)*G s + 4*s*((-K*(p:ℝ))*((p-1:ℤ):ℝ)*s^(p-2)) =
      (2*(-K*(p:ℝ)))*((d:ℝ)+2*((p-1:ℤ):ℝ))*s^(p-1) := by
    unfold G
    calc
      _ = 2*(d:ℝ)*((-K*(p:ℝ))*s^(p-1)) +
          4*((-K*(p:ℝ))*((p-1:ℤ):ℝ))*(s*s^(p-2)) := by ring
      _ = _ := by rw [S]; ring
  rw [eq]
  have pn : (p:ℝ) ≤ 0 := by simp [p]
  have bn : (d:ℝ)+2*((p-1:ℤ):ℝ) ≤ 0 := by
    have hdm : (d:ℝ) ≤ m := by exact_mod_cast hm
    simp only [p,Int.cast_sub,Int.cast_neg,Int.cast_natCast,Int.cast_one]
    linarith
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr K0) pn)) bn) (zpow_nonneg s0.le _)

#print axioms laplacian_radial_normSq
#print axioms inversePowerBarrier_laplacian_nonpos
end
end WassersteinHarmonicMapUniqueness
