import MathProofs.PersuasionFeasibleTemplateTrial
import MathProofs.PersuasionUniformHausdorffRate
import MathProofs.PersuasionErosionHorizonRate

/-! Uniform accuracy of every passing batch, independent of which
decoded template produced it. Even an incorrect template can only
succeed with volume-close cells. The additional rational contraction
changes points by o(1/T) and makes true receiver labels strict. -/
namespace JointPriorBiasPersuasion
open Set Filter Metric MeasureTheory
open scoped ENNReal Topology
noncomputable section
variable {d : ℕ} {A : Type*} [Fintype A] [DecidableEq A]

theorem rationalInset_lt_one (d T : ℕ) (hT : 1≤T) : rationalInset d T<1 := by
  have hR : horizonRatio T<1 := by
    unfold horizonRatio
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (show 1<T+1 by omega))
  have hP := pow_lt_one₀ (horizonRatio_positive T).le hR (show d+2≠0 by omega)
  have hCast : ((rationalInset d T):ℝ)=horizonRatio T^(d+2) := by simp [rationalInset]
  exact_mod_cast (show ((rationalInset d T):ℝ)<1 by rwa [hCast])

theorem selectedCandidate_of_mem (l : TrialBatch A d) (hn : (l.map Prod.fst).Nodup)
    (e : A × (Σ m,RationalTrialCandidate d m)) (he : e∈l) :
    selectBatchCandidate l e.1=e.2 := by
  induction l with
  | nil => simp at he
  | cons a as ih =>
    obtain ⟨hN,hn'⟩ := List.nodup_cons.mp hn
    rcases List.mem_cons.mp he with rfl|h
    · rw [selectBatchCandidate,if_pos rfl]
    · have H : a.1≠e.1 := fun h' ↦ hN (h' ▸ List.mem_map_of_mem h)
      rw [selectBatchCandidate,if_neg H]
      exact ih hn' h

theorem selectedCandidate_has_interior (label : (Fin d → ℚ) → A) (T : ℕ)
    (l : RationalCertificateTemplate A d) (r : TrialBatch A d) (S : Finset A)
    (C : A → Set (Fin d → ℝ)) (hC : ∀ a, Convex ℝ (C a))
    (hl : ∀ q, ratVector q∈coordinateSimplex d → label q∈S ∧ ratVector q∈C (label q))
    (hpass : QueryPlan.eval label (volumeCheckedTrial T l)=some r)
    (a : A) (ha : a∈r.map Prod.fst) :
    ratVector (selectBatchCandidate r a).2.seed∈interior (batchBodyAt r a) := by
  obtain ⟨hn,hprep,_⟩ := (volumeCheckedTrial_iff label T l r).mp hpass
  obtain ⟨hkeys,hs⟩ := prepareBatch_sound label T l r S C hC hl hprep
  have hnd : (r.map Prod.fst).Nodup := by rwa [hkeys]
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp ha
  rw [selectedCandidate_of_mem r hnd e he,batchBodyAt_eq_of_mem r hnd e he]
  exact (hs e he).2.2

theorem volume_real_cell_positive (C : Set (Fin d → ℝ)) (hC : C⊆coordinateSimplex d)
    (h : (interior C).Nonempty) : 0<volume.real C := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  have hf : volume C≠∞ := ne_of_lt ((measure_mono hC).trans_lt (coordinateSimplex_isCompact d).measure_lt_top)
  exact (ENNReal.toReal_pos_iff).2 ⟨(measure_ball_pos volume x hr).trans_le
    (measure_mono (hs.trans interior_subset)),lt_top_iff_ne_top.mpr hf⟩

theorem certified_chart_pointwise_accuracy
    (hd : 0<d) (C : Set (Fin d → ℝ)) (hC : Convex ℝ C) (hCD : C⊆coordinateSimplex d)
    (hInt : (interior C).Nonempty) :
    ∃ L>0, ∃ T₀ : ℕ, ∀ T≥T₀, ∀ Q⊆C,
      Q.Nonempty → IsCompact Q → volume.real (C\Q)≤(batchEpsilon d T:ℝ) →
      ∀ x∈C, ∃ y∈Q,dist x y≤L*(horizonRatio T)^(((d:ℝ)+1)/(d:ℝ)) := by
  obtain ⟨z,hz⟩ := hInt
  obtain ⟨ρ,hρ,hb⟩ := Metric.isOpen_iff.mp isOpen_interior z hz
  have hfin : volume C≠∞ := ne_of_lt ((measure_mono hCD).trans_lt (coordinateSimplex_isCompact d).measure_lt_top)
  have hbound : ∀ x∈C,dist z x≤1 := by
    intro x hx
    have h := chart_chord_param_dist_le z x (hCD (interior_subset hz)) (hCD hx) 0 1
    simpa [chord] using h
  have hballf : volume (ball (0:Fin d→ℝ) 1)≠∞ := measure_ball_lt_top.ne
  have hballPos : 0<volume.real (ball (0:Fin d→ℝ) 1) :=
    ENNReal.toReal_pos_iff.mpr ⟨measure_ball_pos _ _ zero_lt_one,lt_top_iff_ne_top.mpr hballf⟩
  have hf : Module.finrank ℝ (Fin d→ℝ)=d := by simp
  obtain ⟨L,hL,T₀,hG⟩ := uniform_certified_hausdorff_horizon_rate
    (volume : Measure (Fin d → ℝ)) hC hfin (hb.trans interior_subset) hρ zero_le_one hbound
    (by simpa [hf] using hd) hballPos hballf
  refine ⟨L,hL,T₀,fun T hT Q hQ hne hc hvol x hx ↦ ?_⟩
  have hHd := hG T hT Q hQ
  rw [hf] at hHd
  have hε : (batchEpsilon d T:ℝ)=horizonRatio T^(d+1) := by simp [batchEpsilon]
  have hdist := hHd (by simpa only [hε] using hvol)
  have hB := (coordinateSimplex_isCompact d).isBounded
  have hfinite := hausdorffEdist_ne_top_of_nonempty_of_bounded
    (show C.Nonempty from ⟨z,interior_subset hz⟩) hne (hB.subset hCD) (hB.subset (hQ.trans hCD))
  obtain ⟨y,hy,he⟩ := hc.exists_infDist_eq_dist hne x
  exact ⟨y,hy,he.symm ▸ (infDist_le_hausdorffDist_of_mem hx hfinite).trans hdist⟩

theorem chart_missing_cells_eventually_excluded (S : Finset A)
    (C : A → Set (Fin d → ℝ))
    (hCD : ∀ a∈S,C a⊆coordinateSimplex d) (hInt : ∀ a∈S,(interior (C a)).Nonempty) :
    ∀ᶠ T : ℕ in atTop, ∀ a∈S, (batchEpsilon d T:ℝ)<volume.real (C a) := by
  have H : ∀ᶠ T : ℕ in atTop, ∀ a : S, (batchEpsilon d T:ℝ)<volume.real (C a) := by
    rw [eventually_all]
    intro a
    filter_upwards [eventually_horizonPow_lt d (volume.real (C a)) (volume_real_cell_positive _ (hCD a a.prop)
      (hInt a a.prop))] with T hT
    simpa [batchEpsilon] using hT
  exact H.mono fun _ h a ha ↦ h ⟨a,ha⟩

theorem contractedBatchBody_properties (l : TrialBatch A d) (T : ℕ) (hT : 1≤T) (a : A)
    (ha : ratVector (selectBatchCandidate l a).2.seed∈interior (batchBodyAt l a))
    {J : Type*} [Fintype J] (f : J → (Fin d → ℝ) →ᵃ[ℝ] ℝ)
    (hsub : batchBodyAt l a⊆keepAffineComparisons (coordinateSimplex d) f Finset.univ)
    (z : Fin d → ℝ) (hz : ∀ j,0<f j z) :
    (contractedBatchBody l T a).Nonempty ∧ IsCompact (contractedBatchBody l T a) ∧
      Convex ℝ (contractedBatchBody l T a) ∧
      contractedBatchBody l T a⊆batchBodyAt l a ∧
      (∀ x∈contractedBatchBody l T a,∀ j,0<f j x) ∧
      (∀ x∈batchBodyAt l a,∃ y∈contractedBatchBody l T a,dist x y≤(rationalInset d T:ℝ)) := by
  let r := (selectBatchCandidate l a).2
  have he : r.body=batchBodyAt l a := selectedCandidate_body l a
  have hConv : Convex ℝ (batchBodyAt l a) := by rw [← he]; exact finiteHalfspacePolytope_convex _ _
  have hComp : IsCompact (batchBodyAt l a) := by rw [← he]; exact fittedChartPolytope_compact _ _
  have h₀ : (0:ℝ)<(rationalInset d T:ℝ) := by exact_mod_cast rationalInset_pos d T
  have h₁ : (rationalInset d T:ℝ)≤1 := by exact_mod_cast (rationalInset_lt_one d T hT).le
  have H := passing_cell_contraction_strict_close f (batchBodyAt l a) hsub hConv z (ratVector r.seed)
    hz ha (rationalInset d T:ℝ) h₀ h₁
  refine ⟨⟨_,⟨_,interior_subset ha,rfl⟩⟩,?_,?_,H⟩
  · exact hComp.image ((continuous_const.smul continuous_id).add continuous_const)
  · unfold contractedBatchBody
    rw [← he,← contractedCandidate_body r _ (rationalInset_lt_one d T hT)]
    exact finiteHalfspacePolytope_convex _ _

#print axioms volume_real_cell_positive
#print axioms certified_chart_pointwise_accuracy
#print axioms chart_missing_cells_eventually_excluded
#print axioms contractedBatchBody_properties
end
end JointPriorBiasPersuasion
