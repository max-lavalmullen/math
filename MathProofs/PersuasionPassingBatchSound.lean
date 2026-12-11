import MathProofs.PersuasionFixedGoodBatch

/-! Every passing template is sound, including one with an incorrect
facet list or which omitted labels. Omitted labels are assigned the
empty candidate. The actual rational volume gate bounds each true
cell's missing volume and eventually forces every positive cell in. -/
namespace JointPriorBiasPersuasion
open Set MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
variable {d : ℕ} {A : Type*} [DecidableEq A]

def batchBodyAt (l : TrialBatch A d) (a : A) : Set (Fin d → ℝ) :=
  match l with
  | [] => ∅
  | e::es => if e.1=a then e.2.2.body else batchBodyAt es a

theorem batchBodyAt_absent (l : TrialBatch A d) (a : A)
    (h : a∉l.map Prod.fst) : batchBodyAt l a=∅ := by
  induction l with
  | nil => rfl
  | cons e es ih =>
    have he : e.1≠a := fun h' ↦ h (by simp [h'])
    have hn : a∉es.map Prod.fst := fun h' ↦ h (by simp [h'])
    simp [batchBodyAt,he,ih hn]

theorem batchBodyAt_eq_of_mem (l : TrialBatch A d) (hl : (l.map Prod.fst).Nodup)
    (r : A × (Σ m,RationalTrialCandidate d m)) (hr : r∈l) :
    batchBodyAt l r.1=r.2.2.body := by
  induction l with
  | nil => simp at hr
  | cons e es ih =>
    obtain ⟨he,hn⟩ := List.nodup_cons.mp hl
    rcases List.mem_cons.mp hr with rfl|hm
    · simp [batchBodyAt]
    · have hne : e.1≠r.1 := fun H ↦ he (H ▸ List.mem_map_of_mem hm)
      simp [batchBodyAt,hne,ih hn hm]

theorem batchBodyAt_properties (l : TrialBatch A d) (S : Finset A)
    (C : A → Set (Fin d → ℝ))
    (h : ∀ e∈l, e.1∈S ∧ e.2.2.body⊆C e.1) :
    ∀ a, MeasurableSet (batchBodyAt l a) ∧ batchBodyAt l a⊆C a := by
  induction l with
  | nil => exact fun a ↦ ⟨MeasurableSet.empty,empty_subset _⟩
  | cons e es ih =>
    intro a
    by_cases ha : e.1=a
    · have hsub := (h e (List.mem_cons_self ..)).2
      simp only [batchBodyAt,if_pos ha]
      exact ⟨(fittedChartPolytope_compact _ _).isClosed.measurableSet,ha ▸ hsub⟩
    · rw [batchBodyAt,if_neg ha]
      exact ih (fun e' h' ↦ h e' (List.mem_cons_of_mem _ h')) a

theorem batchBodyAt_volume_sum (l : TrialBatch A d) (S : Finset A)
    (hn : (l.map Prod.fst).Nodup) (h : ∀ e∈l,e.1∈S) :
    realBatchVolume l=∑ a∈S,volume.real (batchBodyAt l a) := by
  have hh : (l.map (fun e ↦ volume.real (batchBodyAt l e.1)))=
      (l.map (fun e ↦ volume.real e.2.2.body)) := by
    apply List.map_congr_left
    intro e he
    rw [batchBodyAt_eq_of_mem l hn e he]
  unfold realBatchVolume
  rw [← hh]
  have hFuse :
      (l.map (fun e ↦ volume.real (batchBodyAt l e.1))).sum =
        ((l.map Prod.fst).map (fun a ↦ volume.real (batchBodyAt l a))).sum := by
    rw [List.map_map]
    rfl
  rw [hFuse,list_sum_eq_finset_sum_of_nodup _ hn]
  refine Finset.sum_subset ?_ ?_
  · intro a ha
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
    exact h e he
  · intro a _ ha
    rw [batchBodyAt_absent l a (fun H ↦ ha (List.mem_toFinset.mpr H))]
    simp

theorem prepareBatch_sound (label : (Fin d → ℚ) → A) (T : ℕ)
    (l : RationalCertificateTemplate A d) (r : TrialBatch A d) (S : Finset A)
    (C : A → Set (Fin d → ℝ)) (hC : ∀ a, Convex ℝ (C a))
    (hl : ∀ q, ratVector q∈coordinateSimplex d → label q∈S ∧ ratVector q∈C (label q))
    (hr : QueryPlan.eval label (prepareBatch T l)=some r) :
    r.map Prod.fst=l.map Prod.fst ∧
      ∀ e∈r, e.1∈S ∧ e.2.2.body⊆C e.1 ∧ ratVector e.2.2.seed∈interior e.2.2.body := by
  induction l generalizing r with
  | nil =>
    change some [] = some r at hr
    cases hr
    simp
  | cons e es ih =>
    obtain ⟨a,c⟩ := e
    rw [eval_prepareBatch_cons] at hr
    cases h₁ : QueryPlan.eval label (executableCellTrial a c T) with
    | none => simp [h₁] at hr
    | some p =>
      cases h₂ : QueryPlan.eval label (prepareBatch T es) with
      | none => simp [h₁,h₂] at hr
      | some more =>
        simp only [h₁,h₂,Option.bind_some,Option.map_some,Option.some.injEq] at hr
        subst r
        obtain ⟨hm,hsub⟩ := ih _ h₂
        have hk : ∀ q, ratVector q∈coordinateSimplex d → label q=a →
            ratVector q∈(if a∈S then C a else ∅) := by
          intro q hq he
          have H := hl q hq
          rw [he] at H
          simpa only [if_pos H.1] using H.2
        have hconv : Convex ℝ (if a∈S then C a else ∅) := by
          by_cases ha : a∈S
          · simpa only [if_pos ha] using hC a
          · simpa only [if_neg ha] using (convex_empty (𝕜:=ℝ) (E:=Fin d→ℝ))
        obtain ⟨hbody,hint,_⟩ := executableCellTrial_vertex_sound label a c T p h₁ hconv hk
        have ha : a∈S := by
          by_contra! H
          have H' := hbody (interior_subset hint)
          simpa [H] using H'
        rw [if_pos ha] at hbody
        refine ⟨by simp [hm],?_⟩
        intro e he
        rcases List.mem_cons.mp he with rfl|he
        · exact ⟨ha,hbody,hint⟩
        · exact hsub e he

theorem passing_batch_missing_volume (label : (Fin d → ℚ) → A) (T : ℕ)
    (l : RationalCertificateTemplate A d) (r : TrialBatch A d) (S : Finset A)
    (C : A → Set (Fin d → ℝ)) (hC : ∀ a, Convex ℝ (C a))
    (hMC : ∀ a∈S, MeasurableSet (C a))
    (hcover : coordinateSimplex d=⋃ a∈S,C a)
    (hdisj : Set.Pairwise (↑S:Set A) (fun a b ↦ AEDisjoint volume (C a) (C b)))
    (hl : ∀ q, ratVector q∈coordinateSimplex d → label q∈S ∧ ratVector q∈C (label q))
    (hpass : QueryPlan.eval label (volumeCheckedTrial T l)=some r) :
    (∀ a∈S, batchBodyAt r a⊆C a ∧
      volume.real (C a\batchBodyAt r a)≤(batchEpsilon d T:ℝ)) ∧
      (∀ a∈S, (batchEpsilon d T:ℝ)<volume.real (C a) → a∈r.map Prod.fst) := by
  obtain ⟨hn,hprep,hpass⟩ := (volumeCheckedTrial_iff label T l r).mp hpass
  obtain ⟨he,hs⟩ := prepareBatch_sound label T l r S C hC hl hprep
  have hnn : (r.map Prod.fst).Nodup := by rwa [he]
  have hsub (e : A × (Σ m,RationalTrialCandidate d m)) (he : e∈r) := (hs e he).1
  have HQ := batchBodyAt_properties r S C (fun e he ↦ ⟨hsub e he,(hs e he).2.1⟩)
  have hv := passing_batch_volume r T hpass
  rw [batchBodyAt_volume_sum r S hnn hsub] at hv
  have hfinite : volume (coordinateSimplex d)≠∞ := (coordinateSimplex_isCompact d).measure_lt_top.ne
  have hε : 0≤(batchEpsilon d T:ℝ) := by exact_mod_cast (batchEpsilon_pos d T).le
  have H := conservative_real_volume_certificate_sound volume (coordinateSimplex d) S C
    (batchBodyAt r) (fun a ↦ volume.real (batchBodyAt r a)) (volume.real (coordinateSimplex d))
    (batchEpsilon d T:ℝ) hε hfinite hcover hdisj hMC (fun a _ ↦ (HQ a).1)
    (fun a _ ↦ (HQ a).2) (fun _ _ ↦ le_rfl) le_rfl hv
  refine ⟨fun a ha ↦ ⟨(HQ a).2,H a ha⟩,fun a ha hv' ↦ ?_⟩
  by_contra! ha'
  have HH := H a ha
  rw [batchBodyAt_absent r a ha',diff_empty] at HH
  exact (not_lt_of_ge HH) hv'

#print axioms prepareBatch_sound
#print axioms batchBodyAt_volume_sum
#print axioms passing_batch_missing_volume
end
end JointPriorBiasPersuasion
