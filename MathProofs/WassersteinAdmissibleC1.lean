import MathProofs.WassersteinWeakC1Extension
import MathProofs.WassersteinKineticMinimum
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-! The original admissible field really tests against cut-off, variable
heat transforms of class C¹; it is not necessary to assume C∞ regularity
of those transforms at the degeneracy set. -/
open MeasureTheory ProbabilityTheory Set
open scoped ContDiff
namespace WassersteinHarmonicMapUniqueness
noncomputable section

variable {d q : ℕ} {Ω : Set (Coord d)} {κ : Kernel (Coord d) (Coord q)}

theorem admissibleVelocity_weak_C1 [IsFiniteMeasure (phaseMeasure Ω κ)]
    (hΩ : IsOpen Ω) {v : Fin d → Phase d q → Coord q} (hv : AdmissibleVelocity Ω κ v)
    (i : Fin d) {ψ : Phase d q → ℝ} (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ)
    (hdom : tsupport ψ ⊆ Ω ×ˢ univ) :
    (∫ z, fderiv ℝ ψ z (Pi.single i 1,0) + fderiv ℝ ψ z (0,v i z) ∂phaseMeasure Ω κ) = 0 := by
  let ρ := phaseMeasure Ω κ
  let e : Coord d := Pi.single i 1
  let W (z : Phase d q) : Phase d q := (e,v i z)
  have hvI : Integrable (v i) ρ := integrable_pi_iff.mpr
    (fun j ↦ (admissible_coordinate_memLp hv i j).integrable (by norm_num))
  have hWI : Integrable W ρ := (integrable_const e).prodMk hvI
  have I := weak_form_extends_to_compactC1 hWI (hΩ.prod isOpen_univ) (by
    intro χ hs hk hχ
    simpa only [W,e,ρ, ← map_add, Prod.mk_add_mk, add_zero, zero_add] using
      hv.2.2 i χ hs hk hχ) hψ hc hdom
  simpa only [W,e,ρ, ← map_add, Prod.mk_add_mk, add_zero, zero_add] using I

#print axioms admissibleVelocity_weak_C1
end
end WassersteinHarmonicMapUniqueness
