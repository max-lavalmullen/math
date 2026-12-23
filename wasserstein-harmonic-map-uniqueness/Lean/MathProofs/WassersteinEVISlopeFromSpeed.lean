import MathProofs.WassersteinEVITwoPoint
import MathProofs.WassersteinFlowInwardTrace

/-! On any positive-time region where the orbits have uniform bounded
speed, the integrated EVI and right continuity of the energy give the
energy's uniform bound on differences between flowed points. -/
open MeasureTheory Set Filter
open scoped Topology NNReal
namespace WassersteinHarmonicMapUniqueness

variable {Y : Type*} [PseudoMetricSpace Y]

theorem evi_one_sided_energy_bound_of_orbit_speed {S : ℝ → Y → Y} {E : Y → ℝ}
    (evi : IntegratedEVI (fun x y ↦ dist x y ^ 2) E S)
    (dec : ∀ x : Y, AntitoneOn (fun t ↦ E (S t x)) (Ici 0))
    {δ t : ℝ} (hδ : 0 ≤ δ) (ht : δ ≤ t) {C : ℝ≥0} (x y : Y)
    (speed : LipschitzOnWith C (fun r ↦ S r x) (Ici δ))
    (right : Tendsto (fun r ↦ E (S r x)) (𝓝[>] t) (𝓝 (E (S t x)))) :
    E (S t x)-E y ≤ C * dist (S t x) y := by
  let D := dist (S t x) y
  have ht0 := hδ.trans ht
  have est (s : ℝ) (hs : t < s) :
      E (S s x)-E y ≤ C*D + (C:ℝ)^2 * (s-t)/2 := by
    obtain ⟨iE, I⟩ := evi x y ht0 hs.le
    have B : (s-t)*(E (S s x)-E y) ≤ ∫ r in t..s, E (S r x)-E y := by
      have h := intervalIntegral.integral_mono_on hs.le
        (intervalIntegrable_const (c := E (S s x)-E y)) (iE.sub intervalIntegrable_const)
        (fun r hr ↦ sub_le_sub_right (dec x (ht0.trans hr.1) (ht0.trans hs.le) hr.2) _)
      simpa only [intervalIntegral.integral_const,smul_eq_mul] using h
    have I' : dist (S s x) y^2/2 + (s-t)*(E (S s x)-E y) ≤ D^2/2 :=
      (add_le_add_left B _).trans I
    have st := speed.dist_le_mul (x := t) (y := s)
      (show t ∈ Ici δ from ht) (show s ∈ Ici δ from ht.trans hs.le)
    rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hs.le),neg_sub] at st
    have P : D ≤ dist (S s x) y + C * (s-t) := by
      unfold D
      exact (dist_triangle _ (S s x) _).trans (by linarith only [st])
    have Q : (dist (S s x) y) ≤ D + C*(s-t) := by
      have H := dist_triangle (S s x) (S t x) y
      rw [dist_comm (S s x) (S t x)] at H
      dsimp only [D]
      linarith only [H,st]
    have Z : D^2 - dist (S s x) y ^ 2 ≤
        (C*(s-t)) * (2*D+C*(s-t)) := by
      have H₁ : 0 ≤ D + dist (S s x) y := add_nonneg dist_nonneg dist_nonneg
      have H₂ : 0 ≤ (C:ℝ)*(s-t) := mul_nonneg C.2 (sub_nonneg.mpr hs.le)
      have U := mul_le_mul_of_nonneg_right (sub_le_iff_le_add.mpr P) H₁
      have V := mul_le_mul_of_nonneg_left
        (show D + dist (S s x) y ≤ 2*D+C*(s-t) by linarith only [Q]) H₂
      nlinarith only [U,V]
    apply (le_of_mul_le_mul_left ?_ (sub_pos.mpr hs))
    nlinarith only [Z,I']
  have A := right.sub (tendsto_const_nhds (x := E y))
  have B₀ : Tendsto (fun s : ℝ ↦ s) (𝓝[>] t) (𝓝 t) := nhdsWithin_le_nhds
  have B : Tendsto (fun s : ℝ ↦ (C:ℝ)*D + (C:ℝ)^2*(s-t)/2)
      (𝓝[>] t) (𝓝 ((C:ℝ)*D)) := by
    simpa only [sub_self,mul_zero,zero_div,add_zero] using
      (tendsto_const_nhds (x := (C:ℝ)*D)).add
        (((tendsto_const_nhds (x := (C:ℝ)^2)).mul
          (B₀.sub (tendsto_const_nhds (x := t)))).div_const 2)
  have ev : ∀ᶠ s : ℝ in 𝓝[>] t, t < s := self_mem_nhdsWithin
  exact le_of_tendsto_of_tendsto A B (ev.mono fun s hs ↦ est s hs)

theorem evi_positive_time_energy_distance_bound {S : ℝ → Y → Y} {E : Y → ℝ}
    (evi : IntegratedEVI (fun x y ↦ dist x y ^ 2) E S)
    (dec : ∀ x : Y, AntitoneOn (fun t ↦ E (S t x)) (Ici 0))
    {δ t s : ℝ} (hδ : 0 ≤ δ) (ht : δ ≤ t) (hs : δ ≤ s) {C : ℝ≥0}
    (speed : ∀ x, LipschitzOnWith C (fun r ↦ S r x) (Ici δ))
    (right : ∀ x r, δ ≤ r → Tendsto (fun u ↦ E (S u x)) (𝓝[>] r) (𝓝 (E (S r x))))
    (x y : Y) :
    |E (S t x)-E (S s y)| ≤ C*dist (S t x) (S s y) := by
  have A := evi_one_sided_energy_bound_of_orbit_speed evi dec hδ ht x (S s y) (speed x) (right x t ht)
  have B := evi_one_sided_energy_bound_of_orbit_speed evi dec hδ hs y (S t x) (speed y) (right y s hs)
  rw [dist_comm] at B
  exact abs_le.mpr ⟨by linarith only [B],A⟩

#print axioms evi_one_sided_energy_bound_of_orbit_speed
#print axioms evi_positive_time_energy_distance_bound
end WassersteinHarmonicMapUniqueness
