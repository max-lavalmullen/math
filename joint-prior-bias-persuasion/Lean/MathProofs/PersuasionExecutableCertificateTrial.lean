import MathProofs.PersuasionExecutableCellTrial
import MathProofs.PersuasionAllRationalVolume
import MathProofs.PersuasionConservativeVolumeTest

/-! Assemble finite cell trials and the exact conservative volume gate
in one graded finite query tree. The prepared list is returned only
after its observed vertex labels and aggregate volume pass. -/
namespace JointPriorBiasPersuasion
open Set MeasureTheory
variable {d : ℕ} {A : Type*} [DecidableEq A]

abbrev TrialBatch (A : Type*) (d : ℕ) := List (A × (Σ m, RationalTrialCandidate d m))

def TrialBatch.bodies (l : TrialBatch A d) : List (Set (Fin d → ℝ)) :=
  l.map fun e ↦ e.2.2.body

def batchEpsilon (d T : ℕ) : ℚ := rationalHorizonRatio T^(d+1)

theorem batchEpsilon_pos (d T : ℕ) : 0<batchEpsilon d T := by
  unfold batchEpsilon rationalHorizonRatio
  positivity

def batchVolumePrecision (d T n : ℕ) : ℚ := batchEpsilon d T/(4*((n+1:ℕ):ℚ))

theorem batchVolumePrecision_pos (d T n : ℕ) : 0<batchVolumePrecision d T n := by
  unfold batchVolumePrecision
  exact div_pos (batchEpsilon_pos d T) (by positivity)

def trialLowerAt (ε : ℚ) (hε : 0<ε) (e : A × (Σ m, RationalTrialCandidate d m)) : ℚ :=
  (trialVolumeBracket e.2.2.rows e.2.2.inset ε hε).1

def batchLower (l : TrialBatch A d) (T : ℕ) : ℚ :=
  (l.map (trialLowerAt (batchVolumePrecision d T l.length) (batchVolumePrecision_pos d T l.length))).sum

def batchUpper (d T n : ℕ) : ℚ :=
  (domainVolumeBracket d (batchVolumePrecision d T n) (batchVolumePrecision_pos d T n)).2

def batchVolumePass (l : TrialBatch A d) (T : ℕ) : Prop :=
  batchUpper d T l.length ≤ batchLower l T + batchEpsilon d T

instance (l : TrialBatch A d) (T : ℕ) : Decidable (batchVolumePass l T) :=
  inferInstanceAs (Decidable (_ ≤ (_ + _ : ℚ)))

noncomputable def realBatchVolume (l : TrialBatch A d) : ℝ :=
  (l.map (fun e ↦ volume.real e.2.2.body)).sum

theorem lowerVolume_gap (ε : ℚ) (hε : 0<ε) (l : TrialBatch A d) :
    let lo := (l.map (trialLowerAt ε hε)).sum
    (lo:ℝ)≤realBatchVolume l ∧ realBatchVolume l-(lo:ℝ)≤(l.length:ℝ)*(ε:ℝ) := by
  induction l with
  | nil => simp [realBatchVolume]
  | cons e es ih =>
    let c := e.2.2
    have hC := trialVolumeBracket_spec c.rows c.inset ε hε
    dsimp only at hC ih ⊢
    have hw : ((trialVolumeBracket c.rows c.inset ε hε).2:ℝ) -
        ((trialVolumeBracket c.rows c.inset ε hε).1:ℝ)<(ε:ℝ) := by exact_mod_cast hC.2.2
    have ha : (trialLowerAt ε hε e:ℝ)≤volume.real e.2.2.body := hC.1
    have hb : volume.real e.2.2.body-(trialLowerAt ε hε e:ℝ)≤(ε:ℝ) := by
      have hUpper : volume.real e.2.2.body≤((trialVolumeBracket c.rows c.inset ε hε).2:ℝ) := hC.2.1
      change volume.real e.2.2.body-((trialVolumeBracket c.rows c.inset ε hε).1:ℝ)≤_
      linarith
    simp only [realBatchVolume,List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,Rat.cast_add]
    constructor
    · exact add_le_add ha ih.1
    · change volume.real e.2.2.body+realBatchVolume es -
        ((trialLowerAt ε hε e:ℝ)+((es.map (trialLowerAt ε hε)).sum:ℚ)) ≤ _
      linarith [ih.2]

theorem batch_volume_bounds (l : TrialBatch A d) (T : ℕ) :
    (batchLower l T:ℝ)≤realBatchVolume l ∧
      realBatchVolume l-(batchLower l T:ℝ)≤(batchEpsilon d T:ℝ)/4 ∧
      volume.real (coordinateSimplex d)≤(batchUpper d T l.length:ℝ) ∧
      (batchUpper d T l.length:ℝ)-volume.real (coordinateSimplex d)≤(batchEpsilon d T:ℝ)/4 := by
  let n := l.length
  let ε := batchVolumePrecision d T n
  obtain ⟨hl,hgap⟩ := lowerVolume_gap ε (batchVolumePrecision_pos d T n) l
  have hU := domainVolumeBracket_spec d ε (batchVolumePrecision_pos d T n)
  dsimp only at hU
  have hEq : (ε:ℝ)=(batchEpsilon d T:ℝ)/(4*((n:ℝ)+1)) := by
    simp [ε,batchVolumePrecision,n]
  have he : (0:ℝ) < (batchEpsilon d T:ℝ) := by exact_mod_cast batchEpsilon_pos d T
  have hsmall : (ε:ℝ)≤(batchEpsilon d T:ℝ)/4 := by
    rw [hEq,div_mul_eq_div_div]
    apply div_le_self (by positivity)
    linarith
  have hsumSmall : (n:ℝ)*(ε:ℝ)≤(batchEpsilon d T:ℝ)/4 := by
    rw [hEq,div_mul_eq_div_div]
    nlinarith only [mul_le_mul_of_nonneg_left
      (show (n:ℝ)/((n:ℝ)+1) ≤ 1 by apply (div_le_one (by positivity)).mpr; linarith)
      (show 0≤(batchEpsilon d T:ℝ)/4 by positivity),
      show (n:ℝ)*((batchEpsilon d T:ℝ)/4/((n:ℝ)+1)) =
        ((batchEpsilon d T:ℝ)/4)*((n:ℝ)/((n:ℝ)+1)) by ring]
  have hg : ((domainVolumeBracket d ε (batchVolumePrecision_pos d T n)).2:ℝ) -
      ((domainVolumeBracket d ε (batchVolumePrecision_pos d T n)).1:ℝ)<(ε:ℝ) := by
    exact_mod_cast hU.2.2
  refine ⟨hl,hgap.trans hsumSmall,hU.2.1,?_⟩
  change ((domainVolumeBracket d ε (batchVolumePrecision_pos d T n)).2:ℝ) -
      volume.real (coordinateSimplex d)≤_
  linarith [hg,hU.1]

theorem passing_batch_volume (l : TrialBatch A d) (T : ℕ)
    (h : batchVolumePass l T) :
    volume.real (coordinateSimplex d) ≤ realBatchVolume l+(batchEpsilon d T:ℝ) := by
  obtain ⟨hL,_,hU,_⟩ := batch_volume_bounds l T
  have h' : (batchUpper d T l.length:ℝ)≤(batchLower l T:ℝ)+(batchEpsilon d T:ℝ) := by
    exact_mod_cast h
  exact hU.trans (h'.trans (add_le_add_right hL _))

theorem batch_passes_with_half_tolerance (l : TrialBatch A d) (T : ℕ)
    (h : volume.real (coordinateSimplex d)≤realBatchVolume l+(batchEpsilon d T:ℝ)/2) :
    batchVolumePass l T := by
  obtain ⟨_,hL,_,hU⟩ := batch_volume_bounds l T
  change batchUpper d T l.length ≤ batchLower l T+batchEpsilon d T
  have h' : (batchUpper d T l.length:ℝ)≤(batchLower l T:ℝ)+(batchEpsilon d T:ℝ) := by
    linarith
  exact_mod_cast h'

def batchGrade (T : ℕ) : RationalCertificateTemplate A d → ℕ
  | [] => 0
  | (_,c)::more => batchGrade T more+executableCellGrade c T

def prepareBatch (T : ℕ) :
    (l : RationalCertificateTemplate A d) → QueryPlan (Fin d → ℚ) A (Option (TrialBatch A d)) (batchGrade T l)
  | [] => .done (some [])
  | (a,c)::more => QueryPlan.bind (fun r ↦ match r with
      | none => .done none
      | some cand => QueryPlan.mapResult (Option.map (List.cons (a,⟨c.2.length,cand⟩)))
          (prepareBatch T more)) (executableCellTrial a c T)

theorem eval_prepareBatch_cons (label : (Fin d → ℚ) → A) (T : ℕ)
    (a : A) (c : RationalCellTemplate d) (l : RationalCertificateTemplate A d) :
    QueryPlan.eval label (prepareBatch T ((a,c)::l))=
      (QueryPlan.eval label (executableCellTrial a c T)).bind (fun cand ↦
        (QueryPlan.eval label (prepareBatch T l)).map (List.cons (a,⟨c.2.length,cand⟩))) := by
  rw [prepareBatch,QueryPlan.eval_bind]
  cases QueryPlan.eval label (executableCellTrial a c T) <;> simp [QueryPlan.eval,QueryPlan.eval_mapResult]

def volumeCheckedTrial (T : ℕ) (l : RationalCertificateTemplate A d) :
    QueryPlan (Fin d → ℚ) A (Option (TrialBatch A d)) (batchGrade T l) :=
  if (l.map Prod.fst).Nodup then
    QueryPlan.mapResult (Option.filter (fun out ↦ decide (batchVolumePass out T))) (prepareBatch T l)
  else .done none

theorem volumeCheckedTrial_iff (label : (Fin d → ℚ) → A) (T : ℕ)
    (l : RationalCertificateTemplate A d) (r : TrialBatch A d) :
    QueryPlan.eval label (volumeCheckedTrial T l)=some r ↔
      (l.map Prod.fst).Nodup ∧ QueryPlan.eval label (prepareBatch T l)=some r ∧ batchVolumePass r T := by
  by_cases h : (l.map Prod.fst).Nodup
  · simp only [volumeCheckedTrial,h,if_pos,QueryPlan.eval_mapResult,true_and]
    cases hr : QueryPlan.eval label (prepareBatch T l) with
    | none => simp
    | some c =>
      by_cases hp : batchVolumePass c T
      · simp only [Option.filter_some,decide_eq_true hp,if_true,Option.some.injEq]
        exact ⟨fun e ↦ ⟨e,e ▸ hp⟩,And.left⟩
      · simp only [Option.filter_some,decide_eq_false hp,Bool.false_eq_true,if_false,
          reduceCtorEq,Option.some.injEq,false_iff]
        rintro ⟨rfl,hcontra⟩
        exact hp hcontra
  · simp [volumeCheckedTrial,h,QueryPlan.eval]

#print axioms batch_volume_bounds
#print axioms passing_batch_volume
#print axioms batch_passes_with_half_tolerance
#print axioms volumeCheckedTrial_iff
end JointPriorBiasPersuasion
