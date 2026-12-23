import MathProofs.WassersteinSignedAntipodalExample
import MathProofs.WassersteinTraceLabel

/-! The disjoint interior atom supports yield the exact label constant
one half rather than one quarter. -/
open MeasureTheory Set Filter
open scoped ENNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section

theorem label_second_of_disjoint_support {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {A : Set X} (hA : MeasurableSet A) (uA : μ Aᶜ = 0) (vA : ν A = 0) :
    (∫ x,(mixtureLabel μ ν x)^2 ∂equalMixture μ ν) = 1/2 := by
  let σ := equalMixture μ ν
  let h := mixtureLabel μ ν
  have mA : μ A = 1 := by
    simpa [uA] using (measure_add_measure_compl (μ:=μ) hA)
  have sA : σ.real A = 1/2 := by
    rw [equalMixture_real,measureReal_def,measureReal_def,mA,vA]
    norm_num
  have IA : (∫ x in A,h x ∂σ) = 1/2 := by
    simpa [h,σ,measureReal_def,mA] using mixtureLabel_setIntegral μ ν A
  have IC : (∫ x in Aᶜ,h x ∂σ) = 0 := by
    simpa [h,σ,measureReal_def,uA] using mixtureLabel_setIntegral μ ν Aᶜ
  have i : Integrable h σ := mixtureLabel_integrable μ ν
  have bh : ∀ᵐ x ∂σ, h x ∈ Icc 0 1 := mixtureLabel_bounds μ ν
  have rA : ∀ᵐ x ∂σ.restrict A, (1:ℝ)-h x = 0 := by
    apply (integral_eq_zero_iff_of_nonneg_ae
      ((ae_restrict_of_ae bh).mono fun x hx ↦ sub_nonneg.mpr hx.2)
      ((integrable_const (1:ℝ)).sub i.integrableOn)).mp
    change (∫ x in A,(1:ℝ)-h x ∂σ) = 0
    rw [integral_sub (integrable_const _) i.integrableOn, setIntegral_const,smul_eq_mul,sA,IA]
    ring
  have rC : ∀ᵐ x ∂σ.restrict Aᶜ, h x = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae ((ae_restrict_of_ae bh).mono fun _ h ↦ h.1)
      i.integrableOn).mp IC
  have sqA : (∫ x in A,(h x)^2 ∂σ) = ∫ x in A,h x ∂σ := by
    apply integral_congr_ae
    filter_upwards [rA] with x hx
    have R : h x = 1 := by linarith
    simp [R]
  have sqC : (∫ x in Aᶜ,(h x)^2 ∂σ) = ∫ x in Aᶜ,h x ∂σ := by
    apply integral_congr_ae
    exact rC.mono fun x hx ↦ by simp [hx]
  change (∫ x,(h x)^2 ∂σ) = _
  rw [← integral_add_compl hA (mixtureLabel_square_integrable μ ν),sqA,sqC,IA,IC,add_zero]

theorem signed_antipodal_label_second {u v : ℝ} (hu : 0<u) (hv : 0<v) :
    let μ := antipodalLaw (signedAtom u v)
    let ν := antipodalLaw (signedAtom u (-v))
    (∫ x,(mixtureLabel μ ν x)^2 ∂equalMixture μ ν) = 1/2 := by
  intro μ ν
  let a := signedAtom u v
  let b := signedAtom u (-v)
  let A : Set (Coord 2) := {a,-a}
  have hA : MeasurableSet A := (measurableSet_singleton (-a)).insert a
  have H (j : Fin 2) : a j = if j=0 then u else v := by fin_cases j <;> rfl
  have sa : μ Aᶜ = 0 := by
    exact (antipodalLaw_supported hA (Set.mem_insert _ _) (Set.mem_insert_of_mem _ (mem_singleton _))).2
  have ba : b≠a := by
    intro c
    have D := congrFun c (1:Fin 2)
    change -v=v at D
    linarith
  have bna : b≠-a := by
    intro c
    have D := congrFun c (0:Fin 2)
    change u = -u at D
    linarith
  have nbna : -b≠-a := fun e ↦ ba (neg_injective e)
  have nba : -b≠a := by
    intro e
    apply bna
    simpa using congrArg Neg.neg e
  have sn : ν A = 0 := by
    change antipodalLaw b A = 0
    simp [A,antipodalLaw,Measure.smul_apply,Measure.add_apply,ba,bna,nba,nbna]
  exact label_second_of_disjoint_support μ ν hA sa sn

#print axioms label_second_of_disjoint_support
#print axioms signed_antipodal_label_second
end
end WassersteinHarmonicMapUniqueness
