import MathProofs.WassersteinDirichletChartPullback
import MathProofs.WassersteinHarmonicLiftTrace
import Mathlib.MeasureTheory.Measure.Haar.Basic

/-! Translated zero-Dirichlet graph tests give the exact discrete
integration-by-parts identity with no differentiability of the flux. -/
open Set Filter MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped Topology ContDiff InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean d
local notation "ℒ" => (volume : Measure E)
local notation "V" => (Lp E 2 ℒ)

theorem translate_dirichlet_graph {S : Set E} (a : zeroDirichletGraph S) (p : E) :
    ∃ t : zeroDirichletGraph ((fun x => x+p) ⁻¹' S),
      ⇑t.val.1 =ᵐ[ℒ] (fun x => a.val.1 (x+p)) ∧
      ⇑t.val.2 =ᵐ[ℒ] (fun x => a.val.2 (x+p)) := by
  let C : E ≃ₜ E := Homeomorph.addRight p
  have cs : ContDiff ℝ ∞ (C : E → E) := contDiff_id.add contDiff_const
  have cm : MeasurePreserving C ℒ ℒ := measurePreserving_add_right _ _
  have der (x : E) : fderiv ℝ C x = ContinuousLinearMap.id ℝ E :=
    ((hasFDerivAt_id (𝕜 := ℝ) x).add_const p).fderiv
  have hb (x : E) : ‖fderiv ℝ C x‖ ≤ ‖ContinuousLinearMap.id ℝ E‖ := (congrArg norm (der x)).le
  let t : zeroDirichletGraph (C ⁻¹' S) :=
    ⟨chartGraphPull C cs cm hb a.val,chartGraphPull_zeroDirichlet C cs cm hb a⟩
  refine ⟨t,chartGraphPull_scalar_ae C cs cm hb a.val,?_⟩
  filter_upwards [chartGraphPull_gradient_ae C cs cm hb a.val] with x hx
  rw [hx,chartFiber,der,adjoint_id,ContinuousLinearMap.id_apply]
  rfl

theorem dirichlet_graph_difference {S D : Set E} (a : zeroDirichletGraph S)
    (p : E) (k : ℝ) (h0 : S ⊆ D) (h1 : (fun x => x+p) ⁻¹' S ⊆ D) :
    ∃ t : zeroDirichletGraph D,
      ⇑t.val.1 =ᵐ[ℒ] (fun x => k • (a.val.1 (x+p) - a.val.1 x)) ∧
      ⇑t.val.2 =ᵐ[ℒ] (fun x => k • (a.val.2 (x+p) - a.val.2 x)) := by
  obtain ⟨b,bs,bg⟩ := translate_dirichlet_graph a p
  let c : zeroDirichletGraph D := ⟨a.val,zeroDirichletGraph_mono h0 a.property⟩
  let f : zeroDirichletGraph D := ⟨b.val,zeroDirichletGraph_mono h1 b.property⟩
  refine ⟨k • (f-c),?_,?_⟩
  · change (⇑(k • (b.val.1-a.val.1) : Lp ℝ 2 ℒ)) =ᵐ[ℒ] _
    filter_upwards [bs,Lp.coeFn_sub b.val.1 a.val.1,Lp.coeFn_smul k (b.val.1-a.val.1)]
      with x hx hx' hx''
    simp only [hx'',hx',Pi.smul_apply,Pi.sub_apply,hx]
  · change (⇑(k • (b.val.2-a.val.2) : V)) =ᵐ[ℒ] _
    filter_upwards [bg,Lp.coeFn_sub b.val.2 a.val.2,Lp.coeFn_smul k (b.val.2-a.val.2)]
      with x hx hx' hx''
    simp only [hx'',hx',Pi.smul_apply,Pi.sub_apply,hx]

theorem discrete_dirichlet_flux_cancellation {S D : Set E}
    (a : zeroDirichletGraph S) (F : V)
    (hW : ∀ t : zeroDirichletGraph D, inner ℝ F t.val.2 = 0)
    (p : E) (k : ℝ) (h0 : S ⊆ D) (h1 : (fun x => x-p) ⁻¹' S ⊆ D) :
    ∫ x : E, inner ℝ (k • (F (x+p) - F x)) (a.val.2 x) ∂ℒ = 0 := by
  obtain ⟨t,_,tg⟩ := dirichlet_graph_difference a (-p) k h0 (by simpa [sub_eq_add_neg] using h1)
  let L : V := Lp.compMeasurePreserving (fun x => x+p) (measurePreserving_add_right ℒ p) F
  let R : V := Lp.compMeasurePreserving (fun x => x + (-p))
    (measurePreserving_add_right ℒ (-p)) a.val.2
  have eL : ⇑L =ᵐ[ℒ] (fun x => F (x+p)) :=
    Lp.coeFn_compMeasurePreserving F (measurePreserving_add_right ℒ p)
  have eR : ⇑R =ᵐ[ℒ] (fun x => a.val.2 (x + (-p))) :=
    Lp.coeFn_compMeasurePreserving a.val.2 (measurePreserving_add_right ℒ (-p))
  have e1 : inner ℝ L a.val.2 = inner ℝ F R := by
    rw [L2.inner_def,L2.inner_def]
    calc
      _ = ∫ x : E, inner ℝ (F (x+p)) (a.val.2 x) ∂ℒ :=
        integral_congr_ae (eL.mono fun x h => congrArg (fun v => inner ℝ v (a.val.2 x)) h)
      _ = ∫ x : E, inner ℝ (F x) (a.val.2 (x + (-p))) ∂ℒ := by
        have J := (measurePreserving_add_right ℒ p).integral_comp
          (Homeomorph.addRight p).toMeasurableEquiv.measurableEmbedding
          (fun x : E => inner ℝ (F x) (a.val.2 (x+(-p))))
        change (∫ x : E, inner ℝ (F (x+p)) (a.val.2 ((x+p)+(-p))) ∂ℒ) = _ at J
        simpa only [add_neg_cancel_right] using J
      _ = _ := integral_congr_ae (eR.mono fun x h => congrArg (inner ℝ (F x)) h.symm)
  have e2 : t.val.2 = k • (R-a.val.2) := by
    apply Lp.ext
    filter_upwards [tg,eR,Lp.coeFn_sub R a.val.2,Lp.coeFn_smul k (R-a.val.2)]
      with x ht hr hd hk
    simp only [ht,hr,hd,hk,Pi.smul_apply,Pi.sub_apply]
  have hh : inner ℝ (k • (L-F)) a.val.2 = 0 := by
    rw [real_inner_smul_left,inner_sub_left,e1,← inner_sub_right,← real_inner_smul_right,← e2,hW]
  rw [L2.inner_def] at hh
  rw [← hh]
  apply integral_congr_ae
  filter_upwards [eL,Lp.coeFn_sub L F,Lp.coeFn_smul k (L-F)] with x hl hd hk
  simp only [hl,hd,hk,Pi.smul_apply,Pi.sub_apply]

theorem coefficient_DQ_product (A : E → E →L[ℝ] E) (v : E → E) (x p : E) (k : ℝ) :
    k • (A (x+p) (v (x+p)) - A x (v x)) =
      A (x+p) (k • (v (x+p) - v x)) + (k • (A (x+p) - A x)) (v x) := by
  simp only [map_smul,map_sub,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,smul_add]
  rw [← smul_add]
  congr 1
  abel

#print axioms discrete_dirichlet_flux_cancellation
#print axioms coefficient_DQ_product
end
end WassersteinHarmonicMapUniqueness
