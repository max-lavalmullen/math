import MathProofs.PersuasionActualReceiverChart
import MathProofs.PersuasionCertifiedExploitation

/-! Apply the uniform geometric certificate to the actual receiver
model. The certified, strictly winning likelihood polytopes are close
enough for the 1/T direct-reference erosion theorem. -/
namespace JointPriorBiasPersuasion
open Set Filter Metric QueryPlan
open scoped Topology
noncomputable section
variable {d : ℕ} {A : Type*} [Fintype A] [DecidableEq A] [Encodable A]

theorem eventual_inset_times_horizon_small (d : ℕ) (c : ℝ) (hc : 0<c) :
    ∀ᶠ T : ℕ in atTop, 1≤T ∧ (rationalInset d T:ℝ)≤c/(T:ℝ) := by
  filter_upwards [eventually_ge_atTop (1:ℕ),eventually_horizonPow_lt d c hc] with T hT hsmall
  have ht : (0:ℝ)<(T:ℝ) := by exact_mod_cast (show 0<T by omega)
  have hE : ((rationalInset d T):ℝ)=horizonRatio T^(d+2) := by simp [rationalInset]
  refine ⟨hT,(le_div_iff₀ ht).mpr ?_⟩
  rw [hE,mul_comm]
  calc
    (T:ℝ)*horizonRatio T^(d+2) ≤ ((T+1:ℕ):ℝ)*horizonRatio T^(d+2) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ T)
        (pow_nonneg (horizonRatio_positive T).le _)
    _ = horizonRatio T^(d+1) := horizonRatio_mul_next T (d+1)
    _ ≤ c := hsmall.le

theorem eventually_passing_learned_model_accuracy (hd : 0<d)
    (μ : Fin (d+1) → ℝ) (α : ℝ) (u : A → Fin (d+1) → ℝ)
    (label : NormalizedProbe (Fin (d+1)) → A) (hLabel : realizesWeakBest μ α u label)
    (hReach : ∀ a, ∃ q∈likelihoodSimplex (Fin (d+1)),strictlyWins μ α u a q)
    (c : ℝ) (hc : 0<c) :
    ∀ᶠ T : ℕ in atTop, 1≤T ∧
      ∀ (l : RationalCertificateTemplate A d) (r : TrialBatch A d),
        eval (label ∘ chartProbe) (volumeCheckedTrial T l)=some r →
        let Q := contractedBatchLikelihood r T
        (∀ a, Convex ℝ (Q a) ∧ IsCompact (Q a) ∧ (Q a).Nonempty ∧ Q a⊆weakCell μ α u a ∧
          (∀ q∈Q a, strictlyWins μ α u a q)) ∧
        (∀ a v, v∈weakCell μ α u a → ∃ q∈Q a, ‖v-q‖≤c/(T:ℝ)) := by
  let C := trueChartCell μ α u
  have hCD (a : A) : C a⊆coordinateSimplex d := fun _ h ↦ h.1
  have hConv (a : A) : Convex ℝ (C a) := trueChartCell_convex μ α u a
  have hInt (a : A) : (interior (C a)).Nonempty := by
    obtain ⟨p,hp,hwin⟩ := trueChartCell_strict_seed μ α u a (hReach a)
    exact ⟨ratVector p,trueChartCell_interior_of_seed μ α u a p hp hwin⟩
  have hLabelR (q : Fin d → ℚ) (hq : ratVector q∈coordinateSimplex d) :
      (label ∘ chartProbe) q∈(Finset.univ:Finset A) ∧ ratVector q∈C ((label ∘ chartProbe) q) :=
    ⟨Finset.mem_univ _,by
      rw [Function.comp_apply,← realChartProbe_cast]
      exact realChartLabel_sound μ α u label hLabel (ratVector q) hq⟩
  let ε₀ := c/(2*((d:ℝ)+1))
  have hε₀ : 0<ε₀ := by positivity
  have hOne (a : A) :
      ∀ᶠ T : ℕ in atTop, ∀ Q⊆C a,
      Q.Nonempty → IsCompact Q → MeasureTheory.volume.real (C a\Q)≤(batchEpsilon d T:ℝ) →
      ∀ x∈C a, ∃ y∈Q,dist x y≤ε₀/(T:ℝ) := by
    obtain ⟨L,hL,T₀,hB⟩ := certified_chart_pointwise_accuracy hd (C a) (hConv a) (hCD a) (hInt a)
    obtain ⟨T₁,_,hP⟩ := certified_rate_fits_one_over_horizon d hd L ε₀ hL.le hε₀
    filter_upwards [eventually_ge_atTop T₀,eventually_ge_atTop T₁] with T hT hT'
    intro Q hSub hNe hComp hLoss x hx
    obtain ⟨y,hy,hD⟩ := hB T hT Q hSub hNe hComp hLoss x hx
    exact ⟨y,hy,hD.trans (hP T hT').le⟩
  have hMany : ∀ᶠ T : ℕ in atTop, ∀ a : A, ∀ Q⊆C a,
      Q.Nonempty → IsCompact Q → MeasureTheory.volume.real (C a\Q)≤(batchEpsilon d T:ℝ) →
      ∀ x∈C a, ∃ y∈Q,dist x y≤ε₀/(T:ℝ) := eventually_all.mpr hOne
  filter_upwards [hMany,eventual_inset_times_horizon_small d ε₀ hε₀,
    chart_missing_cells_eventually_excluded (Finset.univ:Finset A) C (fun a _ ↦ hCD a) (fun a _ ↦ hInt a)]
    with T hh hScale hMissing
  obtain ⟨hT,hInset⟩ := hScale
  refine ⟨hT,fun l r hpass ↦ ?_⟩
  obtain ⟨hLoss,hPresent⟩ := passing_batch_missing_volume (label ∘ chartProbe) T l r
    Finset.univ C hConv (fun a _ ↦ (trueChartCell_closed μ α u a).measurableSet)
    (trueChartCell_cover μ α u label hLabel) (trueChartCell_pairwise_aeDisjoint μ α u hReach) hLabelR hpass
  have ha (a : A) : a∈r.map Prod.fst :=
    hPresent a (Finset.mem_univ _) (hMissing a (Finset.mem_univ _))
  have hInterior (a : A) : ratVector (selectBatchCandidate r a).2.seed∈interior (batchBodyAt r a) :=
    selectedCandidate_has_interior _ T l r Finset.univ C hConv hLabelR hpass a (ha a)
  have hCell (a : A) := hLoss a (Finset.mem_univ _)
  have hStrict (a : A) :
      (contractedBatchBody r T a).Nonempty ∧ IsCompact (contractedBatchBody r T a) ∧
      Convex ℝ (contractedBatchBody r T a) ∧ contractedBatchBody r T a⊆batchBodyAt r a ∧
      (∀ x∈contractedBatchBody r T a, ∀ b,0<receiverChartComparison μ α u a b x) ∧
      (∀ x∈batchBodyAt r a, ∃ y∈contractedBatchBody r T a,
        dist x y≤(rationalInset d T:ℝ)) := by
    obtain ⟨p,_,hp⟩ := trueChartCell_strict_seed μ α u a (hReach a)
    exact contractedBatchBody_properties r T hT a (hInterior a) (receiverChartComparison μ α u a)
      (hCell a).1 (ratVector p) hp
  have hTpos : (0:ℝ)<(T:ℝ) := by exact_mod_cast (show 0<T by omega)
  constructor
  · intro a
    obtain ⟨hne,hcomp,hconv,hsub,hStrictRows,_⟩ := hStrict a
    have Hsub := hsub.trans (hCell a).1
    have H := learned_chart_lift_properties (Hsub.trans (hCD a)) hconv hcomp hne
    refine ⟨H.1,H.2.1,H.2.2.1,?_,?_⟩
    · rintro _ ⟨x,hx,rfl⟩
      exact (trueChartCell_iff μ α u a x).mp (Hsub hx)
    · rintro _ ⟨x,hx,rfl⟩ b hb
      exact sub_pos.mp (by
        have h := hStrictRows x hx ⟨b,hb⟩
        rwa [receiverChartComparison_apply] at h)
  · intro a
    have hCloud : ∀ x∈C a,∃ q∈contractedBatchBody r T a,dist x q≤2*ε₀/(T:ℝ) := by
      let y := (selectBatchCandidate r a).2
      have hy : IsCompact (batchBodyAt r a) := by
        rw [← selectedCandidate_body r a]
        exact fittedChartPolytope_compact _ _
      intro x hx
      obtain ⟨p,hp,hd₁⟩ := hh a _ (hCell a).1
        ⟨_,interior_subset (hInterior a)⟩ hy (hCell a).2 x hx
      obtain ⟨q,hq,hd₂⟩ := (hStrict a).2.2.2.2.2 p hp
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

#print axioms eventual_inset_times_horizon_small
#print axioms eventually_passing_learned_model_accuracy
end
end JointPriorBiasPersuasion
