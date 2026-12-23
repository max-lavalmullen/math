import MathProofs.WassersteinSingularAtoms
import MathProofs.WassersteinPhaseMixture

/-! Measurable antipodal competitors and their exact support and distances. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal BigOperators
namespace WassersteinHarmonicMapUniqueness
noncomputable section

def antipodalKernel {d q : ℕ} (a : Coord d → Coord q) (ma : Measurable a) :
    Kernel (Coord d) (Coord q) :=
  equalKernel (Kernel.deterministic a ma) (Kernel.deterministic (fun x ↦ -a x) ma.neg)

instance antipodalKernel_markov {d q : ℕ} (a : Coord d → Coord q) (ma : Measurable a) :
    IsMarkovKernel (antipodalKernel a ma) := by unfold antipodalKernel; infer_instance

theorem antipodalKernel_apply {d q : ℕ} (a : Coord d → Coord q) (ma : Measurable a)
    (x : Coord d) : antipodalKernel a ma x = antipodalLaw (a x) := by
  simp only [antipodalKernel,equalKernel_apply,Kernel.deterministic_apply,antipodalLaw,equalMixture,halfLaw,smul_add]

theorem antipodalLaw_supported {q : ℕ} {S : Set (Coord q)} (mS : MeasurableSet S)
    {a : Coord q} (p : a∈S) (n : -a∈S) : SupportedLaw S (antipodalLaw a) := by
  refine ⟨inferInstance,?_⟩
  simp [antipodalLaw,Measure.smul_apply,Measure.add_apply,Measure.dirac_apply',mS.compl,p,n]

theorem antipodalLaw_lintegral {q : ℕ} (a : Coord q) (f : Coord q → ℝ≥0∞) :
    (∫⁻ x,f x ∂antipodalLaw a) = (1/2:ℝ≥0∞)*(f a+f (-a)) := by
  rw [antipodalLaw,lintegral_smul_measure,lintegral_add_measure,lintegral_dirac,lintegral_dirac,smul_eq_mul]

theorem antipodalSigns_distances {u v u' v' : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hu' : 0 ≤ u') (hv' : 0 ≤ v') :
    let C := ENNReal.ofReal ((u-u')^2+(v-v')^2)
    wassersteinSquared (antipodalLaw (signedAtom u v)) (antipodalLaw (signedAtom u' v')) = C ∧
      wassersteinSquared (antipodalLaw (signedAtom u (-v))) (antipodalLaw (signedAtom u' (-v'))) = C := by
  intro C
  have A : ∀ j : Fin 2, (|(signedAtom u v) j|-|(signedAtom u' v') j|)^2 =
      ((signedAtom u v) j-(signedAtom u' v') j)^2 := by
    intro j
    fin_cases j <;> simp [signedAtom,abs_of_nonneg,hu,hv,hu',hv']
  have B : ∀ j : Fin 2, (|(signedAtom u (-v)) j|-|(signedAtom u' (-v')) j|)^2 =
      ((signedAtom u (-v)) j-(signedAtom u' (-v')) j)^2 := by
    intro j
    fin_cases j <;> simp [signedAtom,abs_of_nonneg,hu,hv,hu',hv'] <;> ring
  refine ⟨?_,?_⟩
  · simpa [C,signedAtom,Fin.sum_univ_two] using antipodalLaw_wasserstein_isometry_of_abs _ _ A
  · simpa [C,signedAtom,Fin.sum_univ_two,show (-v + v')^2 = (v-v')^2 by ring] using
      antipodalLaw_wasserstein_isometry_of_abs _ _ B

#print axioms antipodalKernel_apply
#print axioms antipodalSigns_distances
end
end WassersteinHarmonicMapUniqueness
