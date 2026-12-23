import MathProofs.WassersteinChartWeakPair
import MathProofs.WassersteinRigidEpigraph

/-! Extend a supported chart piece, then apply a second cutoff to
prevent the reflected portion from leaking into a remote part of
the source. Both ambient representatives are controlled. -/
open MeasureTheory MeasureTheory.Measure Set Filter
open scoped Topology ContDiff InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean d
local notation "ℒ" => (volume : Measure E)

def weakChartExtension (D : Set E) : Prop :=
  ∀ (f : E → ℝ) (G : E → E), MemLp f 2 ℒ → MemLp G 2 ℒ → HasCompactSupport f →
    (∀ z : E, weakDirectionalDerivative ℒ D z f (directionGrad G z)) →
    ∃ w : zeroDirichletGraph (Set.univ : Set E),
      (∀ᵐ x ∂(ℒ).restrict D, w.val.1 x = f x) ∧
      (∀ᵐ x ∂(ℒ).restrict D, w.val.2 x = G x)

theorem sobLpCut_eq_on_ae {H : Type*} [NormedAddCommGroup H]
    {D : Set E} (m : MeasurableSet D) {a b : Lp H 2 ℒ}
    (h : vectorLpCut m a = vectorLpCut m b) : a =ᵐ[(ℒ).restrict D] b := by
  have e : vectorLpCut m (a-b) = 0 := by
    rw [vectorLpCut_sub,h]
    exact sub_self _
  filter_upwards [(vectorLpCut_eq_zero_iff m (a-b)).1 e,
    ae_mono (Measure.restrict_le_self (s := D)) (Lp.coeFn_sub a b)] with x h₁ h₂
  apply sub_eq_zero.mp
  exact h₂.symm.trans h₁

theorem weakChartExtension_univ : weakChartExtension (Set.univ : Set E) := by
  intro f G mf mg fc w
  refine ⟨⟨_,ambient_graph_mem_of_compact_global_weak mf mg fc w⟩,?_,?_⟩
  · simpa only [Measure.restrict_univ] using mf.coeFn_toLp
  · simpa only [Measure.restrict_univ] using mg.coeFn_toLp

theorem weakChartExtension_rigid_epigraph {n : ℕ} (i : Fin (n+1))
    (R : SourceEuclidean (n+1) ≃ₗᵢ[ℝ] SourceEuclidean (n+1)) (c : SourceEuclidean (n+1))
    {g : (Fin n → ℝ) → ℝ} {K : NNReal} (hg : LipschitzWith K g) :
    weakChartExtension (sobRigidEpigraph i R c g) := by
  intro f G mf mg fc w
  obtain ⟨a,h₁,h₂⟩ := sobRigidEpigraph_extension_of_compact_weak i R c hg mf mg fc w
  let m := (sobRigidEpigraph_open i R c hg.continuous).measurableSet
  exact ⟨a, (sobLpCut_eq_on_ae m h₁).trans
    (ae_mono Measure.restrict_le_self mf.coeFn_toLp),
    (sobLpCut_eq_on_ae m h₂).trans (ae_mono Measure.restrict_le_self mg.coeFn_toLp)⟩

theorem localized_weak_chart_pair_extension {Ω D W : Set E} (mΩ : MeasurableSet Ω)
    (agree : Ω ∩ W = D ∩ W) (exD : weakChartExtension D)
    {f χ η : E → ℝ} {G : E → E}
    (mf : MemLp f 2 ℒ) (mg : MemLp G 2 ℒ)
    (w : ∀ z : E, weakDirectionalDerivative ℒ Ω z f (directionGrad G z))
    (sχ : ContDiff ℝ ∞ χ) (cχ : HasCompactSupport χ) (vχ : tsupport χ ⊆ W)
    (sη : ContDiff ℝ ∞ η) (cη : HasCompactSupport η) (vη : tsupport η ⊆ W)
    (one : ∀ x ∈ tsupport χ, η =ᶠ[𝓝 x] 1) :
    ∃ b : zeroDirichletGraph (Set.univ : Set E),
      (∀ᵐ x ∂(ℒ).restrict Ω, b.val.1 x = sobCutState χ f x) ∧
      (∀ᵐ x ∂(ℒ).restrict Ω, b.val.2 x = sobCutGradient χ f G x) := by
  let f₀ := sobCutState χ f
  let G₀ := sobCutGradient χ f G
  have s : tsupport χ ∩ D ⊆ Ω := fun x hx ↦
    (show x ∈ Ω ∩ W from agree.symm ▸ (show x ∈ D ∩ W from ⟨hx.2,vχ hx.1⟩)).1
  obtain ⟨a,af,ag⟩ := exD f₀ G₀ (sobCutState_memLp sχ cχ mf)
    (sobCutGradient_memLp sχ cχ mf mg) cχ.mul_right (sobCutGradient_weak sχ cχ s mf mg w)
  let m₁ := sobCutState_memLp sη cη (Lp.memLp a.val.1)
  let m₂ := sobCutGradient_memLp sη cη (Lp.memLp a.val.1) (Lp.memLp a.val.2)
  let b : zeroDirichletGraph (Set.univ : Set E) :=
    ⟨(m₁.toLp _,m₂.toLp _),sobCut_ambient_graph sη cη (Lp.memLp _) (Lp.memLp _)
      (dirichletGraph_actual_weak_gradient a)⟩
  have q : ∀ᵐ x ∂(ℒ).restrict Ω, x ∈ tsupport η → a.val.1 x = f₀ x ∧ a.val.2 x = G₀ x := by
    have hs : MeasurableSet (tsupport η) := isClosed_closure.measurableSet
    have sub : Ω ∩ tsupport η ⊆ D := fun x hx ↦
      (show x ∈ D ∩ W from agree ▸ (show x ∈ Ω ∩ W from ⟨hx.1,vη hx.2⟩)).1
    have both : ∀ᵐ x ∂(ℒ).restrict (Ω ∩ tsupport η), a.val.1 x = f₀ x ∧ a.val.2 x = G₀ x :=
      ae_mono (Measure.restrict_mono_set _ sub) (af.and ag)
    apply (ae_restrict_iff' hs).mp
    rwa [Measure.restrict_restrict hs,inter_comm]
  have piece (x : E) (h : x ∈ tsupport η → a.val.1 x = f₀ x ∧ a.val.2 x = G₀ x) :
      sobCutState η (⇑a.val.1) x = f₀ x ∧ sobCutGradient η (⇑a.val.1) (⇑a.val.2) x = G₀ x := by
    by_cases hx : x ∈ tsupport χ
    · have hit := one x hx
      have rh : x ∈ tsupport η := subset_tsupport η (by
        change η x ≠ 0
        rw [hit.eq_of_nhds]
        norm_num)
      have J := sobCut_identity (f := ⇑a.val.1) (G := ⇑a.val.2) hit
      exact ⟨J.1.trans (h rh).1,J.2.trans (h rh).2⟩
    · have z : f₀ x = 0 ∧ G₀ x = 0 := sobCut_outside hx
      by_cases hy : x ∈ tsupport η
      · have hzero := h hy
        simp [sobCutState,sobCutGradient,hzero.1,hzero.2,z.1,z.2]
      · have J := sobCut_outside (f := ⇑a.val.1) (G := ⇑a.val.2) hy
        exact ⟨J.1.trans z.1.symm,J.2.trans z.2.symm⟩
  have msub : (ℒ).restrict Ω ≤ ℒ := Measure.restrict_le_self
  refine ⟨b,?_,?_⟩
  · filter_upwards [q,ae_mono msub m₁.coeFn_toLp] with x h t
    exact t.trans (piece x h).1
  · filter_upwards [q,ae_mono msub m₂.coeFn_toLp] with x h t
    exact t.trans (piece x h).2

#print axioms weakChartExtension_univ
#print axioms weakChartExtension_rigid_epigraph
#print axioms localized_weak_chart_pair_extension
end
end WassersteinHarmonicMapUniqueness
