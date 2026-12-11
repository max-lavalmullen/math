import MathProofs.PersuasionUnknownRelevantGeometry
import MathProofs.PersuasionActualLearningGuarantee

/-! All computation remains on the original action alphabet. The
unknown subset is used only to prove that some fixed encoded full
template passes and to analyze the oracle's reference strategy. -/
namespace JointPriorBiasPersuasion
open Set Filter QueryPlan
open scoped Topology
noncomputable section
variable {d : ℕ} {A : Type*} [Fintype A] [DecidableEq A] [Encodable A]

theorem relevant_restrictedWeakCell_eq (μ : Fin (d+1) → ℝ) (α : ℝ)
    (u : A → Fin (d+1) → ℝ) (S : Finset A)
    (label : NormalizedProbe (Fin (d+1)) → A) (hLabel : realizesWeakBest μ α u label)
    (hS : ∀ q,label q∈S) (a : S) :
    weakCell μ α (fun b : S ↦ u b.val) a=weakCell μ α u a.val := by
  ext q
  constructor
  · intro h
    refine ⟨h.1,?_⟩
    have hc (r : Fin (d+1)→ℝ) (hr : r∈likelihoodSimplex (Fin (d+1))) :
        ∃ b∈S,weaklyWins μ α u b r := ⟨label ⟨r,hr⟩,hS _,hLabel _⟩
    exact (weak_relevant_restriction_equivalent μ α u S hc q h.1.1 a.val a.prop).mp
      (fun b hb ↦ h.2 ⟨b,hb⟩)
  · rintro ⟨hq,h⟩
    exact ⟨hq,fun b ↦ h b.val⟩

theorem relevant_strict_reference (μ : Fin (d+1) → ℝ) (α : ℝ)
    (u : A → Fin (d+1) → ℝ) (S : Finset A)
    (hReach : ∀ a∈S, ∃ q∈likelihoodSimplex (Fin (d+1)),strictlyWins μ α u a q)
    (a₀ : A) (ha₀ : a₀∈S) (hprior : strictlyWins μ α u a₀ (fun _ ↦ 1)) :
    ∃ y : S → Fin (d+1) → ℝ, y∈strictDirectSet μ α (fun a : S ↦ u a.val) := by
  have hp : strictlyWins μ α (fun a : S ↦ u a.val) ⟨a₀,ha₀⟩ (fun _ ↦ 1) :=
    fun b hb ↦ hprior b.val (fun H ↦ hb (Subtype.ext H))
  apply exists_strict_direct_reference μ α (fun a : S ↦ u a.val) ⟨a₀,ha₀⟩ hp
  intro a _
  obtain ⟨p,hp,hw⟩ := trueChartCell_strict_seed μ α u a.val (hReach a.val a.prop)
  refine ⟨liftLikelihoodCoordinates (ratVector p),(lift_strictly_positive_iff _).mpr
    ((rationalOpenChart_iff p).mp hp),fun b hb ↦ ?_⟩
  have H := hw ⟨b.val,fun he ↦ hb (Subtype.ext he)⟩
  exact sub_pos.mp (by rwa [receiverChartComparison_apply] at H)

theorem fixed_volume_trial_unknown_relevant_exists (μ : Fin (d+1) → ℝ) (α : ℝ)
    (u : A → Fin (d+1) → ℝ)
    (label : NormalizedProbe (Fin (d+1)) → A) (hLabel : realizesWeakBest μ α u label)
    (S : Finset A) (hS : ∀ q,label q∈S)
    (hReach : ∀ a∈S,∃ q∈likelihoodSimplex (Fin (d+1)),strictlyWins μ α u a q) :
    ∃ l : RationalCertificateTemplate A d,
      ∀ᶠ T : ℕ in atTop, (eval (label ∘ chartProbe) (volumeCheckedTrial T l)).isSome := by
  let respond := label ∘ realChartProbe
  let C := trueChartCell μ α u
  have hEvery (a : A) :
      ∃ cell : RationalCellTemplate d, ∃ K : ℝ, a∈S → 0<K ∧ ∀ᶠ T : ℕ in atTop,
      let r : RationalTrialCandidate d cell.2.length :=
        ⟨cell.1,actualTrialRow respond a cell T,rationalInset d T⟩
      let θ := K*horizonRatio T^(d+2)
      eval (fun q ↦ respond (ratVector q)) (executableCellTrial a cell T)=some r ∧
        θ∈Ioo (0:ℝ) 1 ∧ contractToward (C a) (ratVector cell.1) θ⊆r.body ∧ r.body⊆C a := by
    by_cases ha : a∈S
    · obtain ⟨p,hp,hw⟩ := trueChartCell_strict_seed μ α u a (hReach a ha)
      obtain ⟨cell,K,hK,hPass⟩ := exists_goodCellTrial_for_strict_seed respond a
        (receiverChartComparison μ α u a)
        (fun x hx hEq ↦ hEq ▸ realChartLabel_sound μ α u label hLabel x hx)
        (realChartLabel_strict μ α u label hLabel a) p hp hw
      exact ⟨cell,K,fun _ ↦ ⟨hK,hPass⟩⟩
    · exact ⟨(0,[]),0,fun h ↦ False.elim (ha h)⟩
  choose t K hCell using hEvery
  have H := eventually_volumeChecked_fixedBatch respond S C
    (fun a _ ↦ (trueChartCell_closed μ α u a).measurableSet)
    (trueChartCell_pairwise_relevant μ α u S hReach)
    (trueChartCell_cover_relevant μ α u label hLabel S hS) t K
    (fun a ha ↦ (hCell a ha).1) (fun a ha ↦ (hCell a ha).2)
  refine ⟨S.toList.map (fun a ↦ (a,t a)),?_⟩
  filter_upwards [H] with T hT
  have hEq : (fun q ↦ respond (ratVector q))=label ∘ chartProbe := by
    funext q
    simp [respond,realChartProbe_cast]
  rw [hEq] at hT
  rw [hT]
  simp

theorem fixed_feasible_trial_unknown_relevant_exists (hd : 0<d) (μ : Fin (d+1) → ℝ) (α : ℝ)
    (u : A → Fin (d+1) → ℝ)
    (label : NormalizedProbe (Fin (d+1)) → A) (hLabel : realizesWeakBest μ α u label)
    (S : Finset A) (hS : ∀ q,label q∈S)
    (hReach : ∀ a∈S,∃ q∈likelihoodSimplex (Fin (d+1)),strictlyWins μ α u a q)
    (y : S → Fin (d+1) → ℝ) (hy : y∈strictDirectSet μ α (fun a : S ↦ u a.val)) :
    ∃ l : RationalCertificateTemplate A d,
      ∀ᶠ T : ℕ in atTop, (eval (label ∘ chartProbe) (feasibilityCheckedTrial T l)).isSome := by
  obtain ⟨l,hl⟩ := fixed_volume_trial_unknown_relevant_exists μ α u label hLabel S hS hReach
  obtain ⟨c,hc,hRef⟩ := fixed_reference_uniform_learned_mixture μ α (fun a : S ↦ u a.val) hy
  refine ⟨l,?_⟩
  filter_upwards [hl,eventually_passing_unknown_relevant_accuracy hd μ α u label hLabel S hS hReach c hc]
    with T hV hAcc
  cases hEval : eval (label ∘ chartProbe) (volumeCheckedTrial T l) with
  | none => simp [hEval] at hV
  | some r =>
    obtain ⟨hQ,hClose,_⟩ := hAcc.2 l r hEval
    let Q := contractedBatchLikelihood r T
    let Qr (a : S) := Q a.val
    have hTpos : (0:ℝ)<(T:ℝ) := by exact_mod_cast (show 0<T by have H := hAcc.1; omega)
    let e := (T:ℝ)⁻¹
    have he : 0<e := inv_pos.mpr hTpos
    have he₁ : e≤1 := inv_le_one_of_one_le₀ (by exact_mod_cast hAcc.1)
    have hr : (learnedDirectSet Qr).Nonempty := by
      refine ⟨_,hRef Qr (fun a ↦ ⟨(hQ a a.prop).1,(hQ a a.prop).2.1.isClosed,
        (hQ a a.prop).2.2.1,(hQ a a.prop).2.2.2.1.trans (fun _ h ↦ h.1)⟩)
        (c/(T:ℝ)) (div_pos hc hTpos) ?_ e he he₁
        (by unfold e; rw [div_eq_inv_mul]) y (strictDirectSet_subset_weak μ α _ hy)⟩
      intro a v hv
      rw [relevant_restrictedWeakCell_eq μ α u S label hLabel hS a] at hv
      exact hClose a a.prop v hv
    obtain ⟨z,hz⟩ := hr
    have hFull : (learnedDirectSet Q).Nonempty := ⟨_,(extendRelevant_learned_iff S Q z).mpr hz⟩
    have htest := (trialBatchLPFeasible_iff r T (rationalInset_lt_one d T hAcc.1)).mpr hFull
    rw [(feasibilityCheckedTrial_iff _ T l r).mpr ⟨hEval,htest⟩]
    simp

theorem actual_controller_unknown_relevant_guarantee (hd : 0<d)
    (μ : Fin (d+1) → ℝ) (α : ℝ) (u : A → Fin (d+1) → ℝ)
    (η : ℝ) (hη : 0<η) (hμ : ∀ i,η≤μ i) (hμ1 : ∑ i,μ i=1)
    (label : NormalizedProbe (Fin (d+1)) → A) (hLabel : realizesWeakBest μ α u label)
    (S : Finset A) (hS : ∀ q,label q∈S)
    (hReach : ∀ a∈S,∃ q∈likelihoodSimplex (Fin (d+1)),strictlyWins μ α u a q)
    (y : S → Fin (d+1) → ℝ) (hy : y∈strictDirectSet μ α (fun a : S ↦ u a.val)) (c : ℝ) (hc : 0<c) :
    ∃ K>0, ∀ᶠ T : ℕ in atTop, 1≤T ∧
      let trials := actualSearchTrials d T T A
      let run := scanTemplates (chartProbe 0) trials
      expectedNormalizedProbeRounds μ label T run≤K*Real.log (2*(T:ℝ)) ∧
      ∃ r, eval label run=some r ∧
        let Q := contractedBatchLikelihood r T
        (∀ a∈S, Convex ℝ (Q a) ∧ IsCompact (Q a) ∧ (Q a).Nonempty ∧ Q a⊆weakCell μ α u a ∧
          (∀ q∈Q a, strictlyWins μ α u a q)) ∧
        (∀ a∈S, ∀ v, v∈weakCell μ α u a → ∃ q∈Q a, ‖v-q‖≤c/(T:ℝ)) ∧
        (∀ a∉S,Q a=∅) := by
  obtain ⟨l,hl⟩ := fixed_feasible_trial_unknown_relevant_exists hd μ α u label hLabel S hS hReach y hy
  obtain ⟨K,hK,hSearch⟩ := actualSearch_fixed_success_log_bound μ label η hη hμ hμ1 l hl
  refine ⟨K,hK,?_⟩
  filter_upwards [hSearch,eventually_passing_unknown_relevant_accuracy hd μ α u label hLabel S hS hReach c hc]
    with T hs hAcc
  obtain ⟨hSome,hBound⟩ := hs
  refine ⟨hAcc.1,hBound,?_⟩
  let run := scanTemplates (chartProbe 0) (actualSearchTrials d T T A)
  change (eval label run).isSome=true at hSome
  cases hr : eval label run with
  | none => simp [hr] at hSome
  | some r =>
    obtain ⟨l',hl'⟩ := actualSearch_returned_volume_trial label T r hr
    exact ⟨r,rfl,hAcc.2 l' r hl'⟩

#print axioms relevant_restrictedWeakCell_eq
#print axioms actual_controller_unknown_relevant_guarantee
end
end JointPriorBiasPersuasion
