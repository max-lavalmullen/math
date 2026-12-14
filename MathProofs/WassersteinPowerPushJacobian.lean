import MathProofs.WassersteinConfinedNoiseRecovery
import MathProofs.WassersteinDeterminantConcavity

/-! The regular common-base entropy inequality follows from explicit
pushforward and Jacobian identities. No existence or differentiability
of Brenier maps is asserted here. -/
open MeasureTheory MeasureTheory.Measure Set Filter Matrix
open scoped NNReal ENNReal Matrix
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {q : ℕ} {K : Set (Coord q)}
local notation "Y" => Coord q
local notation "ℒ" => (volume : Measure Y)
local notation "M" => Matrix (Fin q) (Fin q) ℝ

theorem affinityMass_rpow_via_ac_law {β : ℝ} (b0 : 0 < β)
    (μ : Measure Y) [IsFiniteMeasure μ] (ac : μ ≪ ℒ) :
    cellAffinityMass β μ ℒ univ = ∫⁻ x,(μ.rnDeriv ℒ x)^(β-1) ∂μ := by
  rw [← lintegral_rnDeriv_mul ac (((Measure.measurable_rnDeriv μ ℒ).pow_const _).aemeasurable)]
  simp only [cellAffinityMass,setLIntegral_univ]
  apply lintegral_congr_ae
  filter_upwards [Measure.rnDeriv_ne_top μ ℒ] with x hx
  let r := μ.rnDeriv ℒ x
  change r^β = r*r^(β-1)
  calc
    _ = r^(1+(β-1)) := by rw [show (1:ℝ)+(β-1)=β by ring]
    _ = r^1*r^(β-1) := ENNReal.rpow_add_of_add_pos hx 1 _ (by linarith)
    _ = _ := by rw [ENNReal.rpow_one]

structure ConfinedPowerPushJacobian (μ : Measure Y) (a : ProbabilityMeasure K)
    (F : Y → Y) (J : Y → ℝ) : Prop where
  mF : Measurable F
  mJ : Measurable J
  push : μ.map F = confinedLaw a
  ac : confinedLaw a ≪ ℒ
  positive : ∀ᵐ x ∂μ, 0 < J x
  change_density : ∀ᵐ x ∂μ,
    (confinedLaw a).rnDeriv ℒ (F x) * ENNReal.ofReal (J x) = μ.rnDeriv ℒ x

theorem confined_affinityMass_from_push_jacobian {β : ℝ} (b0 : 0 < β)
    {μ : Measure Y} [IsFiniteMeasure μ] {a : ProbabilityMeasure K} {F : Y → Y} {J : Y → ℝ}
    (H : ConfinedPowerPushJacobian μ a F J) :
    cellAffinityMass β (confinedLaw a) ℒ univ =
      ∫⁻ x, (μ.rnDeriv ℒ x)^(β-1)*ENNReal.ofReal (J x)^(1-β) ∂μ := by
  rw [affinityMass_rpow_via_ac_law b0 _ H.ac]
  have Aq := congrArg (fun m : Measure Y ↦ ∫⁻ x, ((confinedLaw a).rnDeriv ℒ x)^(β-1) ∂m) H.push.symm
  change (∫⁻ x, ((confinedLaw a).rnDeriv ℒ x)^(β-1) ∂confinedLaw a) =
    ∫⁻ x, ((confinedLaw a).rnDeriv ℒ x)^(β-1) ∂μ.map F at Aq
  rw [Aq,lintegral_map (show Measurable (fun x : Y ↦ ((confinedLaw a).rnDeriv ℒ x)^(β-1)) from
    (Measure.measurable_rnDeriv (confinedLaw a) ℒ).pow_const (β-1)) H.mF]
  have neTop : ∀ᵐ x ∂μ,(confinedLaw a).rnDeriv ℒ (F x) ≠ ⊤ := by
    apply ae_of_ae_map (μ:=μ) (p:=fun y ↦ (confinedLaw a).rnDeriv ℒ y ≠ ⊤) H.mF.aemeasurable
    rw [H.push]
    exact H.ac.ae_le (Measure.rnDeriv_ne_top _ _)
  apply lintegral_congr_ae
  filter_upwards [H.positive,H.change_density,neTop] with x j0 eq rs
  let c := ENNReal.ofReal (J x)
  have c0 : c ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr j0
  have cn : c ≠ ⊤ := ENNReal.ofReal_ne_top
  change ((confinedLaw a).rnDeriv ℒ (F x))^(β-1) = (μ.rnDeriv ℒ x)^(β-1)*c^(1-β)
  change (confinedLaw a).rnDeriv ℒ (F x)*c = μ.rnDeriv ℒ x at eq
  rw [← eq,ENNReal.mul_rpow_of_ne_top rs cn, mul_assoc,← ENNReal.rpow_add _ _ c0 cn,
    show β-1+(1-β)=0 by ring,ENNReal.rpow_zero,mul_one]

theorem confined_entropy_convex_of_push_jacobians {β : ℝ} (b0 : 0 < β) (b1 : β < 1)
    (hq : 0 < q) (bc : (q:ℝ)*(1-β) ≤ 1) (hK : IsCompact K)
    {μ : Measure Y} [IsFiniteMeasure μ] {x y z : ProbabilityMeasure K}
    {U V W : Y → Y} {A B : Y → M} {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (HP : ∀ᵐ w ∂μ, (A w).PosDef ∧ (B w).PosDef)
    (HU : ConfinedPowerPushJacobian μ x U (fun w ↦ (A w).det))
    (HV : ConfinedPowerPushJacobian μ y V (fun w ↦ (B w).det))
    (HW : ConfinedPowerPushJacobian μ z W (fun w ↦ ((1-t) • A w+t • B w).det)) :
    confinedPowerEnergy β z ≤ (1-t)*confinedPowerEnergy β x+t*confinedPowerEnergy β y := by
  let a := ENNReal.ofReal (1-t)
  let b := ENNReal.ofReal t
  let r (w : Y) := (μ.rnDeriv ℒ w)^(β-1)
  let g (w : Y) := r w*(ENNReal.ofReal (A w).det)^(1-β)
  let h (w : Y) := r w*(ENNReal.ofReal (B w).det)^(1-β)
  let f (w : Y) := r w*(ENNReal.ofReal ((1-t) • A w+t • B w).det)^(1-β)
  have leF : ∀ᵐ w ∂μ, a*g w+b*h w ≤ f w := by
    filter_upwards [HP] with w ⟨hA,hB⟩
    have P := matrix_posDef_power_jacobian hq b1.le bc (A w) (B w) hA hB ht
    have N := (matrix_posDef_det_root_concave_nonneg hq (A w) (B w) hA hB ht).1
    have E := ENNReal.ofReal_le_ofReal P
    rw [ENNReal.ofReal_add (mul_nonneg (sub_nonneg.mpr ht.2) (Real.rpow_nonneg hA.det_pos.le _))
      (mul_nonneg ht.1 (Real.rpow_nonneg hB.det_pos.le _)),
      ENNReal.ofReal_mul (sub_nonneg.mpr ht.2),ENNReal.ofReal_mul ht.1,
      ← ENNReal.ofReal_rpow_of_nonneg hA.det_pos.le (sub_nonneg.mpr b1.le),
      ← ENNReal.ofReal_rpow_of_nonneg hB.det_pos.le (sub_nonneg.mpr b1.le),
      ← ENNReal.ofReal_rpow_of_nonneg N (sub_nonneg.mpr b1.le)] at E
    have R := mul_le_mul_right' E (r w)
    convert R using 1 <;> simp only [a,b,g,h,f] <;> ring
  have mg : Measurable g := ((Measure.measurable_rnDeriv μ ℒ).pow_const _).mul
    ((HU.mJ.ennreal_ofReal).pow_const _)
  have mh : Measurable h := ((Measure.measurable_rnDeriv μ ℒ).pow_const _).mul
    ((HV.mJ.ennreal_ofReal).pow_const _)
  have I := lintegral_mono_ae leF
  rw [lintegral_add_left (mg.const_mul a),lintegral_const_mul _ mg,lintegral_const_mul _ mh] at I
  change a*(∫⁻ w, r w*(ENNReal.ofReal (A w).det)^(1-β) ∂μ) +
    b*(∫⁻ w, r w*(ENNReal.ofReal (B w).det)^(1-β) ∂μ) ≤
      ∫⁻ w, r w*(ENNReal.ofReal ((1-t) • A w+t • B w).det)^(1-β) ∂μ at I
  rw [← confined_affinityMass_from_push_jacobian b0 HU,← confined_affinityMass_from_push_jacobian b0 HV,
    ← confined_affinityMass_from_push_jacobian b0 HW] at I
  have X := confined_affinityMass_entropy b0 b1 hK x
  have Y' := confined_affinityMass_entropy b0 b1 hK y
  have Z := confined_affinityMass_entropy b0 b1 hK z
  have L := ENNReal.toReal_mono Z.2 I
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top X.2)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top Y'.2),ENNReal.toReal_mul,ENNReal.toReal_mul,
    X.1,Y'.1,Z.1,show a.toReal = 1-t from ENNReal.toReal_ofReal (sub_nonneg.mpr ht.2),
    show b.toReal = t from ENNReal.toReal_ofReal ht.1] at L
  linarith only [L]

#print axioms affinityMass_rpow_via_ac_law
#print axioms confined_affinityMass_from_push_jacobian
#print axioms confined_entropy_convex_of_push_jacobians
end
end WassersteinHarmonicMapUniqueness
