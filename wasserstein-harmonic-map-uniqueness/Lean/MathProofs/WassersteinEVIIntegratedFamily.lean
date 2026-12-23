import MathProofs.WassersteinEVIIntegratedLimit
import MathProofs.WassersteinEVITwoPoint

/-! Existence of a continuous integrated-EVI family from common-base
convexity. The semigroup and contraction properties are separate. -/
open MeasureTheory Set Filter
open scoped Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {X : Type*} [MetricSpace X] [CompactSpace X]

theorem compact_common_base_has_integrated_EVI {E : X → ℝ}
    (gc : HasCommonBaseSquaredConvexity E) (lsc : LowerSemicontinuous E)
    {R : ℝ} (R0 : 0 ≤ R) (spread : ∀ x y, E x-E y ≤ R) :
    ∃ S : ℝ → X → X,
      (∀ a, Continuous (fun t ↦ S t a)) ∧ (∀ a, S 0 a = a) ∧
      IntegratedEVI (fun a b ↦ dist a b^2) E S := by
  have lb (a : X) : BddBelow (range E) := by
    refine ⟨E a-R,?_⟩
    rintro _ ⟨z,rfl⟩
    linarith only [spread a z]
  choose S cS zero _ all using fun a : X ↦ entropy_minimizing_movement_curve gc lsc (lb a) R0 spread a
  let L (t : ℝ) : Set.Ici (0:ℝ) := ⟨max t 0,mem_Ici.mpr (le_max_right _ _)⟩
  have lC : Continuous L :=
    (continuous_id.max continuous_const).subtype_mk _
  let U (t : ℝ) (a : X) := S a (L t)
  have UC (a : X) : Continuous (fun t ↦ U t a) := (cS a).comp lC
  have UL0 : L 0 = ⟨0,mem_Ici.mpr (le_rfl : (0:ℝ) ≤ 0)⟩ := by
    apply Subtype.ext
    exact max_self _
  refine ⟨U,UC,fun a ↦ (congrArg (S a) UL0).trans (zero a),?_⟩
  intro a y r s r0 rs
  let h (n : ℕ) : ℝ := 1/((n:ℝ)+1)
  have h0 (n : ℕ) : 0 < h n := by dsimp [h]; positivity
  have hL : Tendsto h atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_add
      (tendsto_const_nhds (x:=(1:ℝ))))
  choose x ix ste using fun n ↦ entropy_resolvent_chain_exists lsc (lb a) (h0 n) a
  have lim (t : ℝ) (t0 : 0 ≤ t) :
      Tendsto (fun n ↦ resolventRightStep (h n) (x n) t) atTop (𝓝 (U t a)) := by
    have eq : (L t : ℝ) = t := max_eq_left t0
    have T := resolvent_rightStep_tendsto_of_movement_limit h0 hL x (L t) (S a (L t))
      (all a (L t) h h0 hL x ix ste)
    rw [eq] at T
    exact T
  exact entropy_resolvent_integrated_EVI_at_one_start gc lsc R0 spread h0 hL x ste
    (fun t ↦ U t a) (UC a) lim y r0 rs

#print axioms compact_common_base_has_integrated_EVI
end
end WassersteinHarmonicMapUniqueness
