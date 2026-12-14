import MathProofs.WassersteinDirichletCutoffGraph
import MathProofs.WassersteinTangentialGraphDQ

/-! The localized difference of two graph elements is a genuine
zero-Dirichlet test, with the full product-rule gradient. -/
open Set Filter MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped Topology ContDiff InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean d
local notation "ℒ" => (volume : Measure E)
local notation "U" => (Lp ℝ 2 ℒ)
local notation "V" => (Lp E 2 ℒ)

set_option maxHeartbeats 1400000 in
theorem localized_graph_DQ_test {G S : Set E} (v : zeroDirichletGraph G)
    (p : E) (k : ℝ) {χ : E → ℝ} (cs : ContDiff ℝ ∞ χ)
    {M N : ℝ} (B : ∀ x, ‖χ x‖ ≤ M) (D : ∀ x, ‖gradient χ x‖ ≤ N)
    (sub0 : G ∩ tsupport χ ⊆ S)
    (sub1 : ((fun x => x+p) ⁻¹' G) ∩ tsupport χ ⊆ S) :
    ∃ t : zeroDirichletGraph S,
      ⇑t.val.1 =ᵐ[ℒ] (fun x => χ x * (k * (v.val.1 (x+p) - v.val.1 x))) ∧
      ⇑t.val.2 =ᵐ[ℒ] (fun x => χ x • (k • (v.val.2 (x+p) - v.val.2 x)) +
        (k*(v.val.1 (x+p) - v.val.1 x)) • gradient χ x) := by
  obtain ⟨w,ws,wg⟩ := translate_dirichlet_graph v p
  let a : zeroDirichletGraph S := ⟨dirichletCutoffPair cs B D w.val,
    zeroDirichletGraph_mono sub1 (dirichletCutoffPair_mem cs B D w)⟩
  let b : zeroDirichletGraph S := ⟨dirichletCutoffPair cs B D v.val,
    zeroDirichletGraph_mono sub0 (dirichletCutoffPair_mem cs B D v)⟩
  refine ⟨k • (a-b),?_,?_⟩
  · change (⇑(k • (a.val.1-b.val.1) : U)) =ᵐ[ℒ] _
    filter_upwards [ws,cutoffPair_scalar_ae cs B D w.val,cutoffPair_scalar_ae cs B D v.val,
      Lp.coeFn_sub a.val.1 b.val.1,Lp.coeFn_smul k (a.val.1-b.val.1)] with x h ha hb hc hd
    change a.val.1 x = _ at ha
    change b.val.1 x = _ at hb
    rw [hd]
    change k * ((a.val.1-b.val.1) x) = _
    rw [hc]
    change k * (a.val.1 x-b.val.1 x) = _
    rw [ha,hb,h]
    ring
  · change (⇑(k • (a.val.2-b.val.2) : V)) =ᵐ[ℒ] _
    filter_upwards [ws,wg,cutoffPair_gradient_ae cs B D w.val,
      cutoffPair_gradient_ae cs B D v.val,Lp.coeFn_sub a.val.2 b.val.2,
      Lp.coeFn_smul k (a.val.2-b.val.2)] with x h i ha hb hc hd
    change a.val.2 x = _ at ha
    change b.val.2 x = _ at hb
    rw [hd]
    change k • ((a.val.2-b.val.2) x) = _
    rw [hc]
    change k • (a.val.2 x-b.val.2 x) = _
    rw [ha,hb,h,i]
    simp only [smul_sub,smul_add,mul_sub,sub_smul,mul_smul]
    rw [smul_comm k (χ x),smul_comm k (χ x)]
    abel

set_option maxHeartbeats 800000 in
theorem localized_graph_DQ_cancellation {G S D : Set E} (v : zeroDirichletGraph G)
    (F : V) (hW : ∀ t : zeroDirichletGraph D, inner ℝ F t.val.2 = 0)
    (p : E) (k : ℝ) {χ : E → ℝ} (cs : ContDiff ℝ ∞ χ)
    {M N : ℝ} (B : ∀ x, ‖χ x‖ ≤ M) (N' : ∀ x, ‖gradient χ x‖ ≤ N)
    (sub0 : G ∩ tsupport χ ⊆ S)
    (sub1 : ((fun x => x+p) ⁻¹' G) ∩ tsupport χ ⊆ S)
    (h0 : S ⊆ D) (h1 : (fun x => x-p) ⁻¹' S ⊆ D) :
    ∫ x : E, inner ℝ (k • (F (x+p) - F x))
      (χ x • (k • (v.val.2 (x+p) - v.val.2 x)) +
        (k*(v.val.1 (x+p) - v.val.1 x)) • gradient χ x) ∂ℒ = 0 := by
  obtain ⟨a,_,ha⟩ := localized_graph_DQ_test v p k cs B N' sub0 sub1
  rw [← discrete_dirichlet_flux_cancellation a F hW p k h0 h1]
  exact integral_congr_ae (ha.mono fun x h =>
    congrArg (inner ℝ (k • (F (x+p)-F x))) h.symm)

#print axioms localized_graph_DQ_test
#print axioms localized_graph_DQ_cancellation
end
end WassersteinHarmonicMapUniqueness
