import MathProofs.WassersteinGaussianClassicalHeat

/-! Joint source-time / latent-space first jet for a Gaussian kernel.
This jet is applied to the old continuity-equation test on a source
region where the cutoff is strictly positive. -/
open MeasureTheory ProbabilityTheory Set Filter ContinuousLinearMap
open scoped NNReal ENNReal BigOperators ContDiff Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section

theorem gaussianKernel_contDiffAt_pos {q : ℕ} {p : ℝ × HeatCoord q}
    (ht : 0 < p.1) (z : HeatCoord q) :
    ContDiffAt ℝ ∞ (fun p : ℝ × HeatCoord q ↦ gaussianRealHeatKernel p.1 p.2 z) p := by
  have Hp : 0 < 4 * Real.pi * p.1 := by have := Real.pi_pos; positivity
  have A : ContDiffAt ℝ ∞ (fun p : ℝ × HeatCoord q ↦
      heatNormalizingConstant q p.1) p := by
    unfold heatNormalizingConstant
    exact (((contDiffAt_const.mul contDiffAt_fst).sqrt Hp.ne').inv (Real.sqrt_pos.mpr Hp).ne').pow _
  have B : ContDiffAt ℝ ∞ (fun p : ℝ × HeatCoord q ↦ ∑ j,(z j-p.2 j)^2) p := by
    apply ContDiffAt.sum
    intro j _
    exact (contDiffAt_const.sub ((contDiffAt_pi.mp contDiffAt_snd) j)).pow 2
  exact A.mul ((B.neg.div (contDiffAt_const.mul contDiffAt_fst) (by
    show 4*p.1 ≠ 0
    positivity)).exp)

def gaussianKernelTimeFactor {q : ℕ} (t : ℝ) (y z : HeatCoord q) : ℝ :=
  -(q:ℝ)/(2*t)+(∑ j,(z j-y j)^2)/(4*t^2)

def gaussianKernelLatentFactor {q : ℕ} (t : ℝ) (y z u : HeatCoord q) : ℝ :=
  (∑ j,(z j-y j)*u j)/(2*t)

theorem gaussianKernel_directionalAt {q : ℕ} {t : ℝ} (ht : 0 < t)
    (y z u : HeatCoord q) (c : ℝ) :
    fderiv ℝ (fun p : ℝ × HeatCoord q ↦ gaussianRealHeatKernel p.1 p.2 z) (t,y) (c,u) =
      gaussianRealHeatKernel t y z *
        (c*gaussianKernelTimeFactor t y z + gaussianKernelLatentFactor t y z u) := by
  let K (p : ℝ × HeatCoord q) := gaussianRealHeatKernel p.1 p.2 z
  let L (e : ℝ) : ℝ × HeatCoord q := (t,y) + e • (c,u)
  have hL : HasDerivAt L (c,u) (0:ℝ) := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const (c,u)).const_add (t,y)
  have DC : HasFDerivAt K (fderiv ℝ K (t,y)) (t,y) :=
    ((gaussianKernel_contDiffAt_pos (p := (t,y)) ht z).differentiableAt (by simp)).hasFDerivAt
  have h0 : L 0 = (t,y) := by simp [L]
  have DC' : HasFDerivAt K (fderiv ℝ K (t,y)) (L 0) := by rwa [h0]
  have D' : HasDerivAt (K ∘ L) ((fderiv ℝ K (t,y)) (c,u)) (0:ℝ) :=
    HasFDerivAt.comp_hasDerivAt (0:ℝ) DC' hL
  have DT : HasDerivAt (fun e : ℝ ↦ t+e*c) c 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).mul_const c).const_add t
  have D1a : HasDerivAt (heatNormalizingConstant q) (-(q:ℝ)/(2*t)*heatNormalizingConstant q t) (t+(0:ℝ)*c) := by
    simpa using heatNormalizer_hasDerivAt (q:=q) ht
  have D1 := D1a.comp (0:ℝ) DT
  simp only [zero_mul,add_zero] at D1
  have D2 (j : Fin q) : HasDerivAt (fun e : ℝ ↦ z j - (y j+e*u j)) (-u j) 0 := by
    simpa using (((hasDerivAt_id (0:ℝ)).mul_const (u j)).const_add (y j)).const_sub (z j)
  have D3 (j : Fin q) : HasDerivAt (fun e : ℝ ↦ (z j - (y j+e*u j))^2)
      (2*(z j-y j)*(-u j)) 0 := by simpa using (D2 j).pow 2
  have D4 := (HasDerivAt.fun_sum (u := Finset.univ) (fun j _ ↦ D3 j)).neg
  have D5 := DT.const_mul 4
  have H : 4 * (t+(0:ℝ)*c) ≠ 0 := by simp [ht.ne']
  have D6 := (D4.div D5 H).exp
  have R := D1.mul D6
  have RR : HasDerivAt (K ∘ L)
      (gaussianRealHeatKernel t y z *
        (c*gaussianKernelTimeFactor t y z + gaussianKernelLatentFactor t y z u)) 0 := by
    convert R using 1
    simp only [zero_mul,add_zero, Function.comp_apply, Pi.div_apply,Pi.neg_apply]
    unfold gaussianRealHeatKernel gaussianKernelTimeFactor gaussianKernelLatentFactor
    have hh : (∑ j : Fin q, 2*(z j-y j)*(-u j)) = -2*∑ j,(z j-y j)*u j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hh]
    field_simp [ht.ne']
    ring
  exact D'.unique RR

#print axioms gaussianKernel_contDiffAt_pos
#print axioms gaussianKernel_directionalAt
end
end WassersteinHarmonicMapUniqueness
