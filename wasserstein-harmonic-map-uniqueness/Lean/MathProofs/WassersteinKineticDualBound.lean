import MathProofs.WassersteinWeakDualCoordinates

/-! The converse weak-dual inequality for every finite joint test. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d q : ℕ} {Ω : Set (Coord d)} {κ : Kernel (Coord d) (Coord q)}
local notation "ρ" => phaseMeasure Ω κ
variable [IsFiniteMeasure (phaseMeasure Ω κ)]

theorem finite_kinetic_bounds_each_weak_dual (h : dirichletEnergy Ω κ < ⊤)
    (c : WeakTest Ω q →₀ ℝ) :
    dualRhs (weakFieldRhs (ρ)) c - ‖dualCombo (weakRieszTest (ρ)) c‖^2/2 ≤
      (dirichletEnergy Ω κ).toReal := by
  classical
  obtain ⟨v,hv,he,_⟩ := kineticAction_has_minimizer h
  let V := packAdmissibleField hv
  have a := packAdmissibleField_mem_tests hv
  have f (j : WeakTest Ω q) : ⟪weakRieszTest (ρ) j,V⟫_ℝ = weakFieldRhs (ρ) j :=
    (weakRieszTest_eval _ _ _).trans (a j)
  have e : ⟪dualCombo (weakRieszTest (ρ)) c,V⟫_ℝ = dualRhs (weakFieldRhs (ρ)) c := by
    simp only [dualCombo,dualRhs,Finsupp.linearCombination_apply,Finsupp.sum,sum_inner,
      real_inner_smul_left,smul_eq_mul,f]
  have ev : (dirichletEnergy Ω κ).toReal = ‖V‖^2/2 := by
    rw [he,← kineticAction_congr_fields (packAdmissibleField_ae hv),kineticAction_fieldRepresentative,
      ENNReal.toReal_ofReal (by positivity)]
    ring
  rw [← e,ev]
  have A := sq_nonneg ‖dualCombo (weakRieszTest (ρ)) c-V‖
  rw [norm_sub_sq_real] at A
  linarith

theorem weak_dual_ofReal_le_kinetic (c : WeakTest Ω q →₀ ℝ) :
    ENNReal.ofReal (dualRhs (weakFieldRhs (ρ)) c - ‖dualCombo (weakRieszTest (ρ)) c‖^2/2) ≤
      dirichletEnergy Ω κ := by
  by_cases H : dirichletEnergy Ω κ = ⊤
  · rw [H]; exact le_top
  · rw [← ENNReal.ofReal_toReal H]
    exact ENNReal.ofReal_le_ofReal (finite_kinetic_bounds_each_weak_dual (lt_top_iff_ne_top.mpr H) c)

#print axioms finite_kinetic_bounds_each_weak_dual
#print axioms weak_dual_ofReal_le_kinetic
end
end WassersteinHarmonicMapUniqueness
