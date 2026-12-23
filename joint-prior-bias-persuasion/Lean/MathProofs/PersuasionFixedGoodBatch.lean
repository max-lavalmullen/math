import MathProofs.PersuasionGoodCellTrial
import MathProofs.PersuasionExecutableCertificateTrial

/-! A fixed finite good template really passes the aggregate rational
volume gate eventually. Independently conditioned cells may use
different homothety constants. There is a single decoded template,
independent of the unknown horizon, not one selected anew for each T. -/
namespace JointPriorBiasPersuasion
open Set Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
variable {d : ℕ} {A : Type*} [DecidableEq A]

theorem exists_goodCellTrial_for_strict_seed
    {J : Type*} [Fintype J] [DecidableEq J]
    (respond : (Fin d → ℝ) → A) (a : A) (f : J → (Fin d → ℝ) →ᵃ[ℝ] ℝ)
    (hsound : ∀ x∈coordinateSimplex d, respond x=a →
      x∈keepAffineComparisons (coordinateSimplex d) f Finset.univ)
    (hstrict : ∀ x∈coordinateSimplex d, (∀ k, 0<f k x) → respond x=a)
    (p : Fin d → ℚ) (hp : rationalOpenChart p) (hwin : ∀ j, 0<f j (ratVector p)) :
    ∃ cell : RationalCellTemplate d, ∃ K>0, ∀ᶠ T : ℕ in atTop,
      let r : RationalTrialCandidate d cell.2.length :=
        ⟨cell.1,actualTrialRow respond a cell T,rationalInset d T⟩
      let θ := K*horizonRatio T^(d+2)
      let P := keepAffineComparisons (coordinateSimplex d) f Finset.univ
      QueryPlan.eval (fun q ↦ respond (ratVector q)) (executableCellTrial a cell T)=some r ∧
        θ∈Ioo (0:ℝ) 1 ∧ contractToward P (ratVector cell.1) θ⊆r.body ∧ r.body⊆P := by
  obtain ⟨S,hS,g,t,ht,hgood⟩ :=
    fixed_cell_template_exists f p ((rationalOpenChart_iff p).mp hp) hwin
  subst t
  let cell : RationalCellTemplate d := (p,S.attach.toList.map g)
  have he : cell.2.length=S.attach.toList.length := List.length_map _
  let idx (i : Fin cell.2.length) : S := S.attach.toList.get (Fin.cast he i)
  have hidx (i : Fin cell.2.length) : cell.2.get i=g (idx i) := by
    change (S.attach.toList.map g).get i=g (S.attach.toList.get (Fin.cast he i))
    simp only [List.get_eq_getElem,List.getElem_map]
    rfl
  have hmem (j : J) : j∈S ↔ ∃ i, (idx i).val=j := by
    constructor
    · intro hj
      obtain ⟨i,hi⟩ := List.mem_iff_get.mp (show (⟨j,hj⟩:S) ∈ S.attach.toList by simp)
      exact ⟨Fin.cast he.symm i,by simpa [idx] using congrArg Subtype.val hi⟩
    · rintro ⟨i,rfl⟩
      exact (idx i).prop
  have hh (i : Fin cell.2.length) : correctFacetGroup S f (idx i).val cell.1 (cell.2.get i) := by
    rw [hidx]
    exact hgood (idx i)
  obtain ⟨K,hK,hpass⟩ := goodCellTrial_passes_eventually respond a f S cell
    (fun i ↦ (idx i).val) hmem hS hsound hstrict hp hwin hh
  exact ⟨cell,K,hK,hpass.mono fun T h ↦ ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩⟩

theorem list_sum_eq_finset_sum_of_nodup (l : List A) (h : l.Nodup) (f : A → ℝ) :
    (l.map f).sum=∑ a∈l.toFinset,f a := by
  induction l with
  | nil => simp
  | cons a as ih =>
    obtain ⟨ha,has⟩ := List.nodup_cons.mp h
    have ha' : a∉as.toFinset := fun H ↦ ha (List.mem_toFinset.mp H)
    simp [List.toFinset_cons,Finset.sum_insert ha',ih has]

def actualBatch (respond : (Fin d → ℝ) → A)
    (t : A → RationalCellTemplate d) (T : ℕ) (l : List A) : TrialBatch A d :=
  l.map fun a ↦ (a,⟨(t a).2.length,(t a).1,actualTrialRow respond a (t a) T,rationalInset d T⟩)

theorem actualBatch_volume_sum (respond : (Fin d → ℝ) → A)
    (t : A → RationalCellTemplate d) (T : ℕ) (l : List A) (hn : l.Nodup) :
    realBatchVolume (actualBatch respond t T l)=∑ a∈l.toFinset,
      volume.real (tightenedChartCandidate (actualTrialRow respond a (t a) T) (rationalInset d T)) := by
  unfold realBatchVolume actualBatch
  rw [List.map_map]
  exact list_sum_eq_finset_sum_of_nodup l hn _

theorem eval_prepare_actualBatch (respond : (Fin d → ℝ) → A) (t : A → RationalCellTemplate d)
    (T : ℕ) (l : List A)
    (h : ∀ a∈l, QueryPlan.eval (fun q ↦ respond (ratVector q)) (executableCellTrial a (t a) T)=
      some ⟨(t a).1,actualTrialRow respond a (t a) T,rationalInset d T⟩) :
    QueryPlan.eval (fun q ↦ respond (ratVector q)) (prepareBatch T (l.map (fun a ↦ (a,t a))))=
      some (actualBatch respond t T l) := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    rw [List.map_cons,eval_prepareBatch_cons,h a (List.mem_cons_self ..),
      ih (fun b hb ↦ h b (List.mem_cons_of_mem _ hb))]
    rfl

theorem eventually_volumeChecked_fixedBatch (respond : (Fin d → ℝ) → A)
    (S : Finset A) (C : A → Set (Fin d → ℝ)) (hc : ∀ a∈S, MeasurableSet (C a))
    (hdisj : Set.Pairwise (↑S:Set A) (fun a b ↦ AEDisjoint volume (C a) (C b)))
    (hcover : coordinateSimplex d=⋃ a∈S,C a)
    (t : A → RationalCellTemplate d) (K : A → ℝ) (hK : ∀ a∈S,0<K a)
    (hcell : ∀ a∈S, ∀ᶠ T : ℕ in atTop,
      let r : RationalTrialCandidate d (t a).2.length :=
        ⟨(t a).1,actualTrialRow respond a (t a) T,rationalInset d T⟩
      let θ := K a*horizonRatio T^(d+2)
      QueryPlan.eval (fun q ↦ respond (ratVector q)) (executableCellTrial (a:A) (t a) T)=some r ∧
        θ∈Ioo (0:ℝ) 1 ∧ contractToward (C a) (ratVector (t a).1) θ⊆r.body ∧ r.body⊆C a) :
    let tt : RationalCertificateTemplate A d := S.toList.map (fun a ↦ (a,t a))
    ∀ᶠ T : ℕ in atTop, QueryPlan.eval (fun q ↦ respond (ratVector q)) (volumeCheckedTrial T tt)=
      some (actualBatch respond t T S.toList) := by
  have hfinite : volume (coordinateSimplex d)≠∞ :=
    (coordinateSimplex_isCompact d).measure_lt_top.ne
  have hsub (a : A) (ha : a∈S) : C a⊆coordinateSimplex d := by
    rw [hcover]
    exact Set.subset_biUnion_of_mem ha
  have hf (a : A) (ha : a∈S) : volume (C a)≠∞ :=
    ne_of_lt ((measure_mono (hsub a ha)).trans_lt (lt_top_iff_ne_top.mpr hfinite))
  have hsum : volume.real (coordinateSimplex d)=∑ a∈S,volume.real (C a) := by
    unfold Measure.real
    rw [hcover,measure_biUnion_finset₀ hdisj (fun a ha ↦ (hc a ha).nullMeasurableSet)]
    exact ENNReal.toReal_sum hf
  let factor : ℝ := ∑ a∈S, (d:ℝ)*K a*volume.real (C a)
  have hMany : ∀ᶠ T : ℕ in atTop, ∀ a : S,
      let r : RationalTrialCandidate d (t a).2.length :=
        ⟨(t a).1,actualTrialRow respond a (t a) T,rationalInset d T⟩
      let θ := K a*horizonRatio T^(d+2)
      QueryPlan.eval (fun q ↦ respond (ratVector q)) (executableCellTrial (a:A) (t a) T)=some r ∧
        θ∈Ioo (0:ℝ) 1 ∧ contractToward (C a) (ratVector (t a).1) θ⊆r.body ∧ r.body⊆C a := by
    rw [eventually_all]
    exact fun a ↦ hcell a a.prop
  dsimp only
  filter_upwards [hMany,eventually_cast_horizon_gt (2*factor)] with T hs hb
  let r (a : A) : RationalTrialCandidate d (t a).2.length :=
    ⟨(t a).1,actualTrialRow respond a (t a) T,rationalInset d T⟩
  have hloss (a : A) (ha : a∈S) : volume.real (C a)-volume.real (r a).body≤
      ((d:ℝ)*K a*volume.real (C a))*horizonRatio T^(d+2) := by
    obtain ⟨_,hθ,hcon,hsa⟩ := hs ⟨a,ha⟩
    have H := contraction_bound_actual_loss volume hθ.1.le hθ.2.le (hf a ha) hcon hsa
    simpa only [Module.finrank_pi,Finset.card_univ,Fintype.card_fin,mul_left_comm,mul_assoc,mul_comm] using H
  have htotal := Finset.sum_le_sum hloss
  rw [Finset.sum_sub_distrib,← hsum,← Finset.sum_mul] at htotal
  have hε : (batchEpsilon d T:ℝ)=horizonRatio T^(d+1) := by simp [batchEpsilon]
  have htolerance : factor*horizonRatio T^(d+2)≤(batchEpsilon d T:ℝ)/2 := by
    have he := mul_le_mul_of_nonneg_right hb.le
      (pow_nonneg (horizonRatio_positive T).le (d+2))
    rw [show d+2=(d+1)+1 by omega,horizonRatio_mul_next] at he
    nlinarith only [he,hε]
  apply (volumeCheckedTrial_iff _ T _ _).mpr
  refine ⟨?_,eval_prepare_actualBatch respond t T S.toList (fun a ha ↦ (hs ⟨a,Finset.mem_toList.mp ha⟩).1),?_⟩
  · simpa [List.map_map,Function.comp_def] using S.nodup_toList
  · apply batch_passes_with_half_tolerance
    rw [actualBatch_volume_sum respond t T S.toList S.nodup_toList,Finset.toList_toFinset]
    change volume.real (coordinateSimplex d)≤(∑ a∈S,volume.real (r a).body)+(batchEpsilon d T:ℝ)/2
    exact sub_le_iff_le_add'.mp (htotal.trans htolerance)

#print axioms exists_goodCellTrial_for_strict_seed
#print axioms eventually_volumeChecked_fixedBatch
end
end JointPriorBiasPersuasion
