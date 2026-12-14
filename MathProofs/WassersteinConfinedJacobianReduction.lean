import MathProofs.WassersteinPowerPushJacobian

/-! The confined manuscript exponent and exact common-base condition:
the remaining regular-law input is the existence of optimal maps with
their change-of-variables identities, not a separate entropy inequality. -/
open MeasureTheory MeasureTheory.Measure Set Filter Matrix
open scoped ENNReal Matrix
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {q : ℕ} {K : Set (Coord q)}
local notation "Y" => Coord q
local notation "ℒ" => (volume : Measure Y)
local notation "M" => Matrix (Fin q) (Fin q) ℝ

def confinedManuscriptβ (q : ℕ) : ℝ := 1-1/(2*(q:ℝ))

theorem confinedManuscriptβ_bounds (hq : 0 < q) :
    0 < confinedManuscriptβ q ∧ confinedManuscriptβ q < 1 ∧
      (q:ℝ)*(1-confinedManuscriptβ q) ≤ 1 := by
  have q0 : 0 < (q:ℝ) := by exact_mod_cast hq
  have q1 : (1:ℝ) ≤ q := by exact_mod_cast (Nat.succ_le_iff.mpr hq)
  have p : 0 < (1:ℝ)/(2*(q:ℝ)) := by positivity
  have lt : (1:ℝ)/(2*(q:ℝ)) < 1 := (div_lt_one (by positivity : 0 < 2*(q:ℝ))).mpr (by linarith)
  have m : (q:ℝ)*(1-(1-1/(2*(q:ℝ)))) = 1/2 := by field_simp [q0.ne']; ring
  exact ⟨sub_pos.mpr lt,sub_lt_self _ p,by unfold confinedManuscriptβ; rw [m]; norm_num⟩

/-- Input still needed from the AC optimal-map theory, with all density
identities written for the same base law and one optimal common-base triple. -/
def ConfinedRegularJacobianInput (cK : Convex ℝ K) : Prop :=
  ∀ a x y : ProbabilityMeasure K,
    confinedLaw a ≪ ℒ → confinedLaw x ≪ ℒ → confinedLaw y ≪ ℒ →
    ∃ (p : ProbabilityMeasure (ConfinedTriple K)) (U V : Y → Y) (A B : Y → M),
      OptimalCommonBaseTriple p a x y ∧
      (∀ᵐ w ∂confinedLaw a, (A w).PosDef ∧ (B w).PosDef) ∧
      ConfinedPowerPushJacobian (confinedLaw a) x U (fun w ↦ (A w).det) ∧
      ConfinedPowerPushJacobian (confinedLaw a) y V (fun w ↦ (B w).det) ∧
      ∀ (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1),
        ConfinedPowerPushJacobian (confinedLaw a) (tripleInterpolatedLaw p cK ht)
          (fun w ↦ (1-t) • U w+t • V w) (fun w ↦ ((1-t) • A w+t • B w).det)

theorem confined_power_common_base_of_regular_jacobians {β : ℝ} (b0 : 0 < β) (b1 : β < 1)
    (hq : 0 < q) (bc : (q:ℝ)*(1-β) ≤ 1)
    (hK : IsCompact K) (k0 : K.Nonempty) (cK : Convex ℝ K)
    (jac : ConfinedRegularJacobianInput cK) :
    @HasCommonBaseSquaredConvexity (ProbabilityMeasure K) (confinedWassersteinMetric hK k0)
      (confinedPowerEnergy β) := by
  by_cases v0 : ℒ K = 0
  · have zero (a : ProbabilityMeasure K) : confinedPowerEnergy β a = 0 := by
      obtain ⟨low,hi⟩ := confinedPowerEnergy_bounds b0 b1 hK a
      apply le_antisymm hi
      simpa only [measureReal_def,v0,ENNReal.toReal_zero,Real.zero_rpow (sub_pos.mpr b1).ne',neg_zero]
        using low
    intro a x y t ht
    obtain ⟨p,hp⟩ := exists_optimal_common_base_triple hK a x y
    refine ⟨tripleInterpolatedLaw p cK ht,?_,optimal_common_base_triple_mix_dist hK k0 hp cK ht⟩
    simp only [zero,mul_zero,add_zero,le_refl]
  · apply confined_power_common_base_of_ac_triples b0 b1 hK k0 cK v0
    intro a x y ha hx hy
    obtain ⟨p,U,V,A,B,hp,hpos,X,Y',Z⟩ := jac a x y ha hx hy
    refine ⟨p,hp,?_⟩
    intro t ht
    exact confined_entropy_convex_of_push_jacobians b0 b1 hq bc hK ht hpos X Y' (Z t ht)

theorem confined_manuscript_common_base_of_regular_jacobians
    (hq : 0 < q) (hK : IsCompact K) (k0 : K.Nonempty) (cK : Convex ℝ K)
    (jac : ConfinedRegularJacobianInput cK) :
    @HasCommonBaseSquaredConvexity (ProbabilityMeasure K) (confinedWassersteinMetric hK k0)
      (confinedPowerEnergy (confinedManuscriptβ q)) := by
  obtain ⟨b0,b1,bc⟩ := confinedManuscriptβ_bounds hq
  exact confined_power_common_base_of_regular_jacobians b0 b1 hq bc hK k0 cK jac

#print axioms confinedManuscriptβ_bounds
#print axioms confined_power_common_base_of_regular_jacobians
#print axioms confined_manuscript_common_base_of_regular_jacobians
end
end WassersteinHarmonicMapUniqueness
