import MathProofs.WassersteinMetricEnergyScalar

/-! The finite energy of the time-shifted EVI competitor is derived from
the original map and scalar shift, not assumed as a convergence statement. -/
open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean d
local notation "ℒ" => (volume : Measure E)

theorem lmtv_pair_scaled (Ω : Set E) (t k : ℝ) (A : E → E → ℝ) :
    lmtvPair Ω t (fun x y ↦ k * A x y) = k * lmtvPair Ω t A := by
  simp_rw [lmtvPair,integral_const_mul]

theorem lmtvDirApprox_nonneg (hd : 0 < d) (Ω : Set E) {t : ℝ}
    (ht : 0 < t) {A : E → E → ℝ} (h : ∀ x y, 0 ≤ A x y) :
    0 ≤ lmtvDirApprox Ω t A :=
  div_nonneg (integral_nonneg (fun x ↦ integral_nonneg (h x)))
    (by have := lmtvCd_pos hd; positivity)

theorem lmtv_shifted_metric_pair_bound
    {Y : Type*} [MetricSpace Y] (hd : 0 < d) {Ω : Set E} (hΩ : IsOpen Ω) (hV : ℒ Ω < ∞)
    {w v : E → Y} {φ : E → ℝ} {k : ℝ} (hk : 0 ≤ k)
    (shift : ∀ x ∈ Ω, ∀ y ∈ Ω, dist (v x) (v y) ≤ dist (w x) (w y) + k*|φ x-φ y|)
    (cw : Measurable (fun p : E × E ↦ dist (w p.1) (w p.2)^2))
    (cv : Measurable (fun p : E × E ↦ dist (v p.1) (v p.2)^2))
    (hp : Measurable φ)
    {C P : ℝ} (hC : 0 ≤ C) (hP : 0 ≤ P)
    (bw : ∀ x ∈ Ω, ∀ y ∈ Ω, dist (w x) (w y)^2 ≤ C)
    (bv : ∀ x ∈ Ω, ∀ y ∈ Ω, dist (v x) (v y)^2 ≤ C)
    (bp : ∀ x ∈ Ω, ‖φ x‖ ≤ P)
    {t : ℝ} (ht : 0 < t) :
    lmtvDirApprox Ω t (fun x y ↦ dist (v x) (v y)^2) ≤
      2*lmtvDirApprox Ω t (fun x y ↦ dist (w x) (w y)^2) + k^2*lmtvScalarApprox Ω t φ φ := by
  let A (x y : E) := dist (v x) (v y)^2
  let B (x y : E) := 2*dist (w x) (w y)^2
  let F (x y : E) := (φ y-φ x)*(φ y-φ x)
  let G (x y : E) := (2*k^2)*F x y
  have Ai : LmtvPairIntegrable Ω t A :=
    lmtvPairIntegrable_of_bounded_measurable hΩ.measurableSet hV t (A := A) cv hC
      (fun x hx y hy ↦ by rw [show A x y = dist (v x) (v y)^2 from rfl, Real.norm_of_nonneg (sq_nonneg _)]; exact bv x hx y hy)
  have Bi : LmtvPairIntegrable Ω t B := by
    apply lmtvPairIntegrable_of_bounded_measurable hΩ.measurableSet hV t (A := B) (cw.const_mul 2)
      (C:=2*C) (by positivity)
    intro x hx y hy
    rw [show B x y = 2*dist (w x) (w y)^2 from rfl,Real.norm_of_nonneg (by positivity)]
    gcongr
    exact bw x hx y hy
  have Gi : LmtvPairIntegrable Ω t G := by
    have D : Measurable (fun p : E × E ↦ φ p.2-φ p.1) :=
      (hp.comp measurable_snd).sub (hp.comp measurable_fst)
    apply lmtvPairIntegrable_of_bounded_measurable hΩ.measurableSet hV t (A:=G)
      ((D.mul D).const_mul _) (C:=(2*k^2)*(2*P)^2) (by positivity)
    intro x hx y hy
    have Fp : ‖φ y-φ x‖ ≤ 2*P := (norm_sub_le _ _).trans (by linarith [bp y hy,bp x hx])
    change ‖(2*k^2)*((φ y-φ x)*(φ y-φ x))‖ ≤ _
    rw [norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ 2*k^2),norm_mul,← pow_two]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) Fp 2) (by positivity)
  have zi : LmtvPairIntegrable Ω t (fun _ _ ↦ 0) := ⟨fun _ _ ↦ by simp [IntegrableOn],by simp⟩
  have Di : LmtvPairIntegrable Ω t (fun x y ↦ B x y + G x y) := by
    refine ⟨fun x hx ↦ (Bi.1 x hx).add (Gi.1 x hx),?_⟩
    refine (Bi.2.add Gi.2).congr ?_
    filter_upwards [ae_restrict_mem (μ := ℒ) hΩ.measurableSet] with x hx
    change (∫ y in Ω ∩ Metric.closedBall x t, B x y) + (∫ y in Ω ∩ Metric.closedBall x t, G x y) =
      ∫ y in Ω ∩ Metric.closedBall x t, B x y + G x y
    exact (integral_add (Bi.1 x hx) (Gi.1 x hx)).symm
  have p : lmtvPair Ω t A ≤ lmtvPair Ω t B + lmtvPair Ω t G := by
    have Z := lmtv_pair_inequality hΩ.measurableSet t Ai zi Di (fun x hx y hy ↦ by
      have hs := pow_le_pow_left₀ dist_nonneg (shift x hx y hy) 2
      rw [abs_sub_comm (φ x) (φ y)] at hs
      simp only [A,B,G,F,add_zero]
      calc
        _ ≤ (dist (w x) (w y)+k*|φ y-φ x|)^2 := hs
        _ ≤ 2*dist (w x) (w y)^2+2*(k*|φ y-φ x|)^2 :=
          by nlinarith [sq_nonneg (dist (w x) (w y)-k*|φ y-φ x|)]
        _ = _ := by rw [mul_pow,sq_abs]; ring)
    have eq : lmtvPair Ω t (fun x y ↦ B x y + G x y) =
        lmtvPair Ω t B + lmtvPair Ω t G := by
      rw [lmtvPair,lmtvPair,lmtvPair,← integral_add Bi.2 Gi.2]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := ℒ) hΩ.measurableSet] with x hx
      exact integral_add (Bi.1 x hx) (Gi.1 x hx)
    have ez : lmtvPair Ω t (fun _ _ ↦ 0) = 0 := by simp [lmtvPair]
    rwa [ez,add_zero,eq] at Z
  let L := lmtvCd d * t^(d+2)
  have hL : 0 < L := mul_pos (lmtvCd_pos hd) (pow_pos ht _)
  have K := div_le_div_of_nonneg_right p (show 0 ≤ 2*L by positivity)
  have pB : lmtvPair Ω t B = 2*lmtvPair Ω t (fun x y ↦ dist (w x) (w y)^2) :=
    lmtv_pair_scaled _ _ _ _
  have pG : lmtvPair Ω t G = (2*k^2)*lmtvPair Ω t F :=
    lmtv_pair_scaled _ _ _ _
  rw [pB,pG,add_div] at K
  have e (J : ℝ) : (2*k^2)*J/(2*L) = k^2*(J/L) := by field_simp [hL.ne']; ring
  rw [e,mul_div_assoc] at K
  simpa only [lmtvDirApprox,lmtvScalarApprox,lmtvPair,A,F,L,mul_assoc] using K

#print axioms lmtvDirApprox_nonneg
#print axioms lmtv_shifted_metric_pair_bound
end
end WassersteinHarmonicMapUniqueness
