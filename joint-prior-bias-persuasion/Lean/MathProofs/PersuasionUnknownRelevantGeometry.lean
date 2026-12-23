import MathProofs.PersuasionActualBatchOnModel
import MathProofs.PersuasionUnknownRelevantActionEmbedding

/-! The same actual controller still learns full-size candidate batches
when the set of relevant actions is unknown. The selected label rule
is used only in the correctness proof, not by the enumeration. -/
namespace JointPriorBiasPersuasion
open Set Filter Metric QueryPlan MeasureTheory
open scoped Topology
noncomputable section
variable {d : ℕ} {A : Type*} [Fintype A] [DecidableEq A] [Encodable A]

theorem trueChartCell_cover_relevant (μ : Fin (d+1) → ℝ) (α : ℝ) (u : A → Fin (d+1) → ℝ)
    (label : NormalizedProbe (Fin (d+1)) → A) (hl : realizesWeakBest μ α u label)
    (S : Finset A) (hS : ∀ q,label q∈S) :
    coordinateSimplex d=⋃ a∈S,trueChartCell μ α u a := by
  ext x
  simp only [mem_iUnion,exists_prop]
  exact ⟨fun hx ↦ ⟨_,hS _,realChartLabel_sound μ α u label hl x hx⟩,fun ⟨a,_,h⟩ ↦ h.1⟩

theorem trueChartCell_pairwise_relevant (μ : Fin (d+1) → ℝ) (α : ℝ)
    (u : A → Fin (d+1) → ℝ) (S : Finset A)
    (hReach : ∀ a∈S,∃ q∈likelihoodSimplex (Fin (d+1)),strictlyWins μ α u a q) :
    Set.Pairwise (↑S:Set A) (fun a b ↦ AEDisjoint MeasureTheory.volume
      (trueChartCell μ α u a) (trueChartCell μ α u b)) := by
  simp_rw [trueChartCell_eq_weakAffineCell]
  apply affine_cells_pairwise_ae_disjoint
  intro a ha
  obtain ⟨p,_,hp⟩ := trueChartCell_strict_seed μ α u a (hReach a ha)
  exact ⟨ratVector p,fun b _ hne ↦ sub_pos.mp (hp ⟨b,hne.symm⟩)⟩

theorem eventually_passing_unknown_relevant_accuracy (hd : 0<d)
    (μ : Fin (d+1) → ℝ) (α : ℝ) (u : A → Fin (d+1) → ℝ)
    (label : NormalizedProbe (Fin (d+1)) → A) (hLabel : realizesWeakBest μ α u label)
    (S : Finset A) (hS : ∀ q,label q∈S)
    (hReach : ∀ a∈S, ∃ q∈likelihoodSimplex (Fin (d+1)),strictlyWins μ α u a q)
    (c : ℝ) (hc : 0<c) :
    ∀ᶠ T : ℕ in atTop, 1≤T ∧
      ∀ (l : RationalCertificateTemplate A d) (r : TrialBatch A d),
        eval (label ∘ chartProbe) (volumeCheckedTrial T l)=some r →
        let Q := contractedBatchLikelihood r T
        (∀ a∈S, Convex ℝ (Q a) ∧ IsCompact (Q a) ∧ (Q a).Nonempty ∧ Q a⊆weakCell μ α u a ∧
          (∀ q∈Q a, strictlyWins μ α u a q)) ∧
        (∀ a∈S, ∀ v, v∈weakCell μ α u a → ∃ q∈Q a, ‖v-q‖≤c/(T:ℝ)) ∧
        (∀ a∉S,Q a=∅) := by
  let C := trueChartCell μ α u
  have hCD (a : A) : C a⊆coordinateSimplex d := fun _ h ↦ h.1
  have hConv (a : A) : Convex ℝ (C a) := trueChartCell_convex μ α u a
  have hInt (a : A) (ha : a∈S) : (interior (C a)).Nonempty := by
    obtain ⟨p,hp,hwin⟩ := trueChartCell_strict_seed μ α u a (hReach a ha)
    exact ⟨ratVector p,trueChartCell_interior_of_seed μ α u a p hp hwin⟩
  have hLabelR (q : Fin d → ℚ) (hq : ratVector q∈coordinateSimplex d) :
      (label ∘ chartProbe) q∈S ∧ ratVector q∈C ((label ∘ chartProbe) q) :=
    ⟨hS _,by
      rw [Function.comp_apply,← realChartProbe_cast]
      exact realChartLabel_sound μ α u label hLabel (ratVector q) hq⟩
  let ε₀ := c/(2*((d:ℝ)+1))
  have hε₀ : 0<ε₀ := by positivity
  have hOne (a : A) (ha : a∈S) :
      ∀ᶠ T : ℕ in atTop, ∀ Q⊆C a,
      Q.Nonempty → IsCompact Q → MeasureTheory.volume.real (C a\Q)≤(batchEpsilon d T:ℝ) →
      ∀ x∈C a, ∃ y∈Q,dist x y≤ε₀/(T:ℝ) := by
    obtain ⟨L,hL,T₀,hB⟩ := certified_chart_pointwise_accuracy hd (C a) (hConv a) (hCD a) (hInt a ha)
    obtain ⟨T₁,_,hP⟩ := certified_rate_fits_one_over_horizon d hd L ε₀ hL.le hε₀
    filter_upwards [eventually_ge_atTop T₀,eventually_ge_atTop T₁] with T hT hT'
    intro Q hSub hNe hComp hLoss x hx
    obtain ⟨y,hy,hD⟩ := hB T hT Q hSub hNe hComp hLoss x hx
    exact ⟨y,hy,hD.trans (hP T hT').le⟩
  have hMany : ∀ᶠ T : ℕ in atTop, ∀ a : S, ∀ Q⊆C a,
      Q.Nonempty → IsCompact Q → MeasureTheory.volume.real (C a\Q)≤(batchEpsilon d T:ℝ) →
      ∀ x∈C a, ∃ y∈Q,dist x y≤ε₀/(T:ℝ) := eventually_all.mpr (fun a ↦ hOne a a.prop)
  filter_upwards [hMany,eventual_inset_times_horizon_small d ε₀ hε₀,
    chart_missing_cells_eventually_excluded S C (fun a _ ↦ hCD a) hInt]
    with T hh hScale hMissing
  obtain ⟨hT,hInset⟩ := hScale
  refine ⟨hT,fun l r hpass ↦ ?_⟩
  obtain ⟨hLoss,hPresent⟩ := passing_batch_missing_volume (label ∘ chartProbe) T l r
    S C hConv (fun a _ ↦ (trueChartCell_closed μ α u a).measurableSet)
    (trueChartCell_cover_relevant μ α u label hLabel S hS) (trueChartCell_pairwise_relevant μ α u S hReach) hLabelR hpass
  have hPresent' (a : A) (ha : a∈S) : a∈r.map Prod.fst := hPresent a ha (hMissing a ha)
  have hInterior (a : A) (ha : a∈S) : ratVector (selectBatchCandidate r a).2.seed∈interior (batchBodyAt r a) :=
    selectedCandidate_has_interior _ T l r S C hConv hLabelR hpass a (hPresent' a ha)
  have hCell (a : A) (ha : a∈S) := hLoss a ha
  have hStrict (a : A) (ha : a∈S) :
      (contractedBatchBody r T a).Nonempty ∧ IsCompact (contractedBatchBody r T a) ∧
      Convex ℝ (contractedBatchBody r T a) ∧ contractedBatchBody r T a⊆batchBodyAt r a ∧
      (∀ x∈contractedBatchBody r T a, ∀ b,0<receiverChartComparison μ α u a b x) ∧
      (∀ x∈batchBodyAt r a, ∃ y∈contractedBatchBody r T a,
        dist x y≤(rationalInset d T:ℝ)) := by
    obtain ⟨p,_,hp⟩ := trueChartCell_strict_seed μ α u a (hReach a ha)
    exact contractedBatchBody_properties r T hT a (hInterior a ha) (receiverChartComparison μ α u a)
      (hCell a ha).1 (ratVector p) hp
  have hTpos : (0:ℝ)<(T:ℝ) := by exact_mod_cast (show 0<T by omega)
  refine ⟨?_,?_,?_⟩
  · intro a ha
    obtain ⟨hne,hcomp,hconv,hsub,hStrictRows,_⟩ := hStrict a ha
    have Hsub := hsub.trans (hCell a ha).1
    have H := learned_chart_lift_properties (Hsub.trans (hCD a)) hconv hcomp hne
    refine ⟨H.1,H.2.1,H.2.2.1,?_,?_⟩
    · rintro _ ⟨x,hx,rfl⟩
      exact (trueChartCell_iff μ α u a x).mp (Hsub hx)
    · rintro _ ⟨x,hx,rfl⟩ b hb
      exact sub_pos.mp (by
        have h := hStrictRows x hx ⟨b,hb⟩
        rwa [receiverChartComparison_apply] at h)
  · intro a ha
    have hCloud : ∀ x∈C a,∃ q∈contractedBatchBody r T a,dist x q≤2*ε₀/(T:ℝ) := by
      let y := (selectBatchCandidate r a).2
      have hy : IsCompact (batchBodyAt r a) := by
        rw [← selectedCandidate_body r a]
        exact fittedChartPolytope_compact _ _
      intro x hx
      obtain ⟨p,hp,hd₁⟩ := hh ⟨a,ha⟩ _ (hCell a ha).1
        ⟨_,interior_subset (hInterior a ha)⟩ hy (hCell a ha).2 x hx
      obtain ⟨q,hq,hd₂⟩ := (hStrict a ha).2.2.2.2.2 p hp
      refine ⟨q,hq,(dist_triangle x p q).trans ?_⟩
      linarith [hd₁,hd₂.trans hInset,show 2*ε₀/(T:ℝ)=2*(ε₀/(T:ℝ)) by ring]
    have H := learned_chart_lift_distance_bound μ α u a (contractedBatchBody r T a)
      (2*ε₀/(T:ℝ)) (by
        intro v hv
        apply hCloud v
        change v∈trueChartCell μ α u a
        rwa [trueChartCell_eq_weakAffineCell])
    have hEq : ((d:ℝ)+1)*(2*ε₀/(T:ℝ))=c/(T:ℝ) := by
      dsimp [ε₀]
      field_simp [hTpos.ne',show (d:ℝ)+1≠0 by positivity] <;> ring
    exact fun v hv ↦ by simpa only [hEq] using H v hv
  · intro a ha
    obtain ⟨_,hprep,_⟩ := (volumeCheckedTrial_iff (label ∘ chartProbe) T l r).mp hpass
    obtain ⟨_,hb⟩ := prepareBatch_sound (label ∘ chartProbe) T l r S C hConv hLabelR hprep
    have hnone : a∉r.map Prod.fst := fun H ↦ by
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp H
      exact ha (hb e he).1
    unfold contractedBatchLikelihood contractedBatchBody
    rw [batchBodyAt_absent r a hnone]
    simp [contractToward]

#print axioms eventually_passing_unknown_relevant_accuracy
end
end JointPriorBiasPersuasion
