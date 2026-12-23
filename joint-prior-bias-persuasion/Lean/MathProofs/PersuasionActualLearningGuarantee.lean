import MathProofs.PersuasionActualBatchOnModel
import MathProofs.PersuasionDirectReference

/-! Assemble the actual model's learning guarantee from the same
controller the policy executes. A fixed instance yields a fixed
successful template; every returned template gives strict, accurate
likelihood cells, and the actual normalized probe cost is logarithmic. -/
namespace JointPriorBiasPersuasion
open Set Filter QueryPlan
open scoped Topology
noncomputable section
variable {d : ℕ} {A : Type*} [Fintype A] [DecidableEq A] [Encodable A]

theorem strictReference_from_reachability (μ : Fin (d+1) → ℝ) (α : ℝ)
    (u : A → Fin (d+1) → ℝ) (a₀ : A)
    (hprior : strictlyWins μ α u a₀ (fun _ ↦ 1))
    (hReach : ∀ a, ∃ q∈likelihoodSimplex (Fin (d+1)),strictlyWins μ α u a q) :
    ∃ y : A → Fin (d+1) → ℝ, y∈strictDirectSet μ α u := by
  apply exists_strict_direct_reference μ α u a₀ hprior
  intro a _
  obtain ⟨p,hp,hw⟩ := trueChartCell_strict_seed μ α u a (hReach a)
  refine ⟨liftLikelihoodCoordinates (ratVector p),
    (lift_strictly_positive_iff (ratVector p)).mpr ((rationalOpenChart_iff p).mp hp),?_⟩
  intro b hb
  exact sub_pos.mp (by
    have h := hw ⟨b,hb⟩
    rwa [receiverChartComparison_apply] at h)

theorem fixed_volume_trial_exists (μ : Fin (d+1) → ℝ) (α : ℝ)
    (u : A → Fin (d+1) → ℝ)
    (label : NormalizedProbe (Fin (d+1)) → A) (hLabel : realizesWeakBest μ α u label)
    (hReach : ∀ a, ∃ q∈likelihoodSimplex (Fin (d+1)),strictlyWins μ α u a q) :
    ∃ l : RationalCertificateTemplate A d,
      ∀ᶠ T : ℕ in atTop, (eval (label ∘ chartProbe) (volumeCheckedTrial T l)).isSome := by
  let respond := label ∘ realChartProbe
  let C := trueChartCell μ α u
  have hEvery (a : A) :
      ∃ cell : RationalCellTemplate d, ∃ K>0, ∀ᶠ T : ℕ in atTop,
      let r : RationalTrialCandidate d cell.2.length :=
        ⟨cell.1,actualTrialRow respond a cell T,rationalInset d T⟩
      let θ := K*horizonRatio T^(d+2)
      eval (fun q ↦ respond (ratVector q)) (executableCellTrial a cell T)=some r ∧
        θ∈Ioo (0:ℝ) 1 ∧ contractToward (C a) (ratVector cell.1) θ⊆r.body ∧ r.body⊆C a := by
    obtain ⟨p,hp,hw⟩ := trueChartCell_strict_seed μ α u a (hReach a)
    refine exists_goodCellTrial_for_strict_seed respond a (receiverChartComparison μ α u a) ?_ ?_ p hp hw
    · intro x hx he
      change label (realChartProbe x)=a at he
      exact he ▸ realChartLabel_sound μ α u label hLabel x hx
    · exact realChartLabel_strict μ α u label hLabel a
  choose t K hK hCell using hEvery
  have H := eventually_volumeChecked_fixedBatch respond (Finset.univ:Finset A) C
    (fun a _ ↦ (trueChartCell_closed μ α u a).measurableSet)
    (trueChartCell_pairwise_aeDisjoint μ α u hReach)
    (trueChartCell_cover μ α u label hLabel) t K (fun a _ ↦ hK a) (fun a _ ↦ hCell a)
  refine ⟨(Finset.univ:Finset A).toList.map (fun a ↦ (a,t a)),?_⟩
  filter_upwards [H] with T hT
  have hEq : (fun q ↦ respond (ratVector q))=label ∘ chartProbe := by
    funext q
    simp [respond,realChartProbe_cast]
  rw [hEq] at hT
  rw [hT]
  simp

theorem fixed_feasible_trial_exists (hd : 0<d) (μ : Fin (d+1) → ℝ) (α : ℝ)
    (u : A → Fin (d+1) → ℝ)
    (label : NormalizedProbe (Fin (d+1)) → A) (hLabel : realizesWeakBest μ α u label)
    (hReach : ∀ a, ∃ q∈likelihoodSimplex (Fin (d+1)),strictlyWins μ α u a q)
    (y : A → Fin (d+1) → ℝ) (hy : y∈strictDirectSet μ α u) :
    ∃ l : RationalCertificateTemplate A d,
      ∀ᶠ T : ℕ in atTop, (eval (label ∘ chartProbe) (feasibilityCheckedTrial T l)).isSome := by
  obtain ⟨l,hl⟩ := fixed_volume_trial_exists μ α u label hLabel hReach
  obtain ⟨c,hc,hRef⟩ := fixed_reference_uniform_learned_mixture μ α u hy
  refine ⟨l,?_⟩
  filter_upwards [hl,eventually_passing_learned_model_accuracy hd μ α u label hLabel hReach c hc]
    with T hVol hAcc
  cases hV : eval (label ∘ chartProbe) (volumeCheckedTrial T l) with
  | none => simp [hV] at hVol
  | some r =>
    obtain ⟨hQ,hClose⟩ := hAcc.2 l r hV
    let Q := contractedBatchLikelihood r T
    have hTpos : (0:ℝ)<(T:ℝ) := by exact_mod_cast (show 0<T by have H := hAcc.1; omega)
    let e := (T:ℝ)⁻¹
    have he : 0<e := inv_pos.mpr hTpos
    have he₁ : e≤1 := inv_le_one_of_one_le₀ (by exact_mod_cast hAcc.1)
    have hr : (learnedDirectSet Q).Nonempty := by
      refine ⟨_,hRef Q (fun a ↦ ⟨(hQ a).1,(hQ a).2.1.isClosed,
        (hQ a).2.2.1,(hQ a).2.2.2.1.trans (fun _ h ↦ h.1)⟩)
        (c/(T:ℝ)) (div_pos hc hTpos) hClose e he he₁
        (by unfold e; rw [div_eq_inv_mul]) y (strictDirectSet_subset_weak μ α u hy)⟩
    have htest := (trialBatchLPFeasible_iff r T (rationalInset_lt_one d T hAcc.1)).mpr hr
    rw [(feasibilityCheckedTrial_iff _ T l r).mpr ⟨hV,htest⟩]
    simp

theorem eval_scan_returned_trial {Q Y R : Type*} (label : Q → Y)
    (dummy : Q) (ts : List (CertificateTrial Q Y R)) (r : R)
    (hr : eval label (scanTemplates dummy ts)=some r) :
    ∃ t∈ts, eval label t.2=some r := by
  induction ts with
  | nil => simp [scanTemplates,eval] at hr
  | cons t ts ih =>
    rw [scanTemplates_eval_cons] at hr
    cases ht : eval label t.2 with
    | none =>
      rw [ht] at hr
      obtain ⟨p,hp,he⟩ := ih hr
      exact ⟨p,List.mem_cons_of_mem _ hp,he⟩
    | some k =>
      rw [ht] at hr
      exact ⟨t,List.mem_cons_self ..,ht.trans hr⟩

theorem actualSearch_returned_volume_trial (label : NormalizedProbe (Fin (d+1)) → A)
    (T : ℕ) (r : TrialBatch A d)
    (hr : eval label (scanTemplates (chartProbe 0) (actualSearchTrials d T T A))=some r) :
    ∃ l : RationalCertificateTemplate A d, eval (label ∘ chartProbe) (volumeCheckedTrial T l)=some r := by
  obtain ⟨p,hp,he⟩ := eval_scan_returned_trial label (chartProbe 0) _ r hr
  obtain ⟨n,_,rfl⟩ := List.mem_map.mp hp
  cases hl : decodeCertificateTemplate (A:=A) d n with
  | none =>
    unfold actualNumberedTrial at he
    rw [hl] at he
    simp [eval] at he
  | some l =>
    have h := evaluate_numbered_trial label T n l hl
    rw [he] at h
    exact ⟨l,((feasibilityCheckedTrial_iff _ T l r).mp h.symm).1⟩

theorem actual_controller_learning_guarantee (hd : 0<d)
    (μ : Fin (d+1) → ℝ) (α : ℝ) (u : A → Fin (d+1) → ℝ)
    (η : ℝ) (hη : 0<η) (hμ : ∀ i,η≤μ i) (hμ1 : ∑ i,μ i=1)
    (label : NormalizedProbe (Fin (d+1)) → A) (hLabel : realizesWeakBest μ α u label)
    (hReach : ∀ a, ∃ q∈likelihoodSimplex (Fin (d+1)),strictlyWins μ α u a q)
    (y : A → Fin (d+1) → ℝ) (hy : y∈strictDirectSet μ α u) (c : ℝ) (hc : 0<c) :
    ∃ K>0, ∀ᶠ T : ℕ in atTop, 1≤T ∧
      let trials := actualSearchTrials d T T A
      let run := scanTemplates (chartProbe 0) trials
      expectedNormalizedProbeRounds μ label T run≤K*Real.log (2*(T:ℝ)) ∧
      ∃ r, eval label run=some r ∧
        let Q := contractedBatchLikelihood r T
        (∀ a, Convex ℝ (Q a) ∧ IsCompact (Q a) ∧ (Q a).Nonempty ∧ Q a⊆weakCell μ α u a ∧
          (∀ q∈Q a, strictlyWins μ α u a q)) ∧
        (∀ a v, v∈weakCell μ α u a → ∃ q∈Q a, ‖v-q‖≤c/(T:ℝ)) := by
  obtain ⟨l,hl⟩ := fixed_feasible_trial_exists hd μ α u label hLabel hReach y hy
  obtain ⟨K,hK,hSearch⟩ := actualSearch_fixed_success_log_bound μ label η hη hμ hμ1 l hl
  refine ⟨K,hK,?_⟩
  filter_upwards [hSearch,eventually_passing_learned_model_accuracy hd μ α u label hLabel hReach c hc]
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

#print axioms strictReference_from_reachability
#print axioms fixed_feasible_trial_exists
#print axioms actual_controller_learning_guarantee
end
end JointPriorBiasPersuasion
