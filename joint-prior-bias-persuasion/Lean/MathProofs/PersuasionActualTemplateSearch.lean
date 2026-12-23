import MathProofs.PersuasionFeasibleTemplateTrial
import MathProofs.PersuasionLogarithmicSearchBudget

/-! The actual horizon-truncated enumeration and retry controller.
Every label request is a valid normalized likelihood, and the search
stops at its first passing template. When one fixed decoded template
passes, all subsequent dimensions and candidate counts drop from the
expected-round bound. -/
namespace JointPriorBiasPersuasion
open Set Filter QueryPlan
open scoped Topology
universe uQ uP uY uR
namespace QueryPlan
variable {Q : Type uQ} {P : Type uP} {Y : Type uY} {R : Type uR}

def mapQueries (f : Q → P) {n : ℕ} : QueryPlan Q Y R n → QueryPlan P Y R n
  | .done r => .done r
  | .ask q k => .ask (f q) fun y ↦ mapQueries f (k y)

theorem eval_mapQueries (label : P → Y) (f : Q → P) {n : ℕ} (p : QueryPlan Q Y R n) :
    eval label (mapQueries f p)=eval (label ∘ f) p := by
  induction p with
  | done => rfl
  | ask q k ih => exact ih (label (f q))

end QueryPlan

variable {d : ℕ} {A : Type*} [Fintype A] [DecidableEq A] [Encodable A]

def validRationalChart (q : Fin d → ℚ) : Prop := (∀ i, 0≤q i) ∧ ∑ i,q i≤1
instance (q : Fin d → ℚ) : Decidable (validRationalChart q) :=
  inferInstanceAs (Decidable ((∀ i, 0≤q i) ∧ ∑ i,q i≤1))

theorem validRationalChart_iff (q : Fin d → ℚ) :
    validRationalChart q ↔ ratVector q∈coordinateSimplex d := by
  change ((∀ i, 0≤q i) ∧ ∑ i,q i≤1) ↔
    ((∀ i, (0:ℝ)≤(q i:ℝ)) ∧ ∑ i,(q i:ℝ)≤1)
  constructor <;> rintro ⟨h₁,h₂⟩ <;> exact ⟨fun i ↦ by exact_mod_cast h₁ i,by exact_mod_cast h₂⟩

noncomputable def chartProbe (q : Fin d → ℚ) : NormalizedProbe (Fin (d+1)) :=
  if h : validRationalChart q then ⟨liftLikelihoodCoordinates (ratVector q),
    (lift_mem_likelihoodSimplex_iff _).mpr ((validRationalChart_iff q).mp h)⟩
  else ⟨liftLikelihoodCoordinates 0,(lift_mem_likelihoodSimplex_iff _).mpr (by
    refine ⟨fun i ↦ le_rfl,?_⟩
    simp)⟩

theorem chartProbe_on_domain (q : Fin d → ℚ) (hq : ratVector q∈coordinateSimplex d) :
    (chartProbe q).val=liftLikelihoodCoordinates (ratVector q) := by
  simp only [chartProbe,dif_pos ((validRationalChart_iff q).mpr hq)]

noncomputable def actualNumberedTrial (T n : ℕ) :
    CertificateTrial (NormalizedProbe (Fin (d+1))) A (TrialBatch A d) :=
  match decodeCertificateTemplate (A:=A) d n with
  | none => ⟨0,.done none⟩
  | some l => ⟨_,mapQueries chartProbe (feasibilityCheckedTrial T l)⟩

noncomputable def actualSearchTrials (d T n : ℕ) (A : Type*) [Fintype A] [DecidableEq A] [Encodable A] :
    List (CertificateTrial (NormalizedProbe (Fin (d+1))) A (TrialBatch A d)) :=
  (List.range n).map (actualNumberedTrial T)

theorem evaluate_numbered_trial (label : NormalizedProbe (Fin (d+1)) → A) (T n : ℕ)
    (l : RationalCertificateTemplate A d)
    (h : decodeCertificateTemplate (A:=A) d n=some l) :
    eval label (actualNumberedTrial T n).2=eval (label ∘ chartProbe) (feasibilityCheckedTrial T l) := by
  unfold actualNumberedTrial
  rw [h]
  exact eval_mapQueries _ _ _

def batchStaticCost (l : RationalCertificateTemplate A d) : ℕ :=
  (l.map (fun e ↦ templateVertexBound d e.2.2.length + (templateEndpoints e.2).length + 1)).sum

def batchChordCount (l : RationalCertificateTemplate A d) : ℕ :=
  (l.map (fun e ↦ e.2.2.length*d)).sum

theorem batchGrade_eq_cost (l : RationalCertificateTemplate A d) (T : ℕ) :
    batchGrade T l=batchStaticCost l+batchChordCount l*horizonBisectionQueries d T := by
  induction l with
  | nil => simp [batchGrade,batchStaticCost,batchChordCount]
  | cons e es ih =>
    obtain ⟨a,c⟩ := e
    simp only [batchGrade,ih,batchStaticCost,batchChordCount,List.map_cons,List.sum_cons,executableCellGrade]
    rw [Nat.add_mul,← Nat.mul_assoc]
    omega

def numberedStaticCost (d n : ℕ) (A : Type*) [Encodable A] [DecidableEq A] : ℕ :=
  match decodeCertificateTemplate (A:=A) d n with
  | none => 1
  | some l => batchStaticCost l+1

def numberedChordCount (d n : ℕ) (A : Type*) [Encodable A] [DecidableEq A] : ℕ :=
  match decodeCertificateTemplate (A:=A) d n with
  | none => 0
  | some l => batchChordCount l

theorem actualNumberedTrial_grade (T n : ℕ) :
    ((actualNumberedTrial (A:=A) (d:=d) T n).1+1)=numberedStaticCost d n A+
      numberedChordCount d n A*horizonBisectionQueries d T := by
  unfold actualNumberedTrial numberedStaticCost numberedChordCount
  cases decodeCertificateTemplate (A:=A) d n with
  | none => simp
  | some l => simp [batchGrade_eq_cost,Nat.add_right_comm]

theorem actualSearch_budget_on_list (T : ℕ) (l : List ℕ) :
    trialListBudget (l.map (actualNumberedTrial (A:=A) (d:=d) T))=
      (l.map (fun n ↦ numberedStaticCost d n A)).sum+
        (l.map (fun n ↦ numberedChordCount d n A)).sum*horizonBisectionQueries d T := by
  induction l with
  | nil => simp [trialListBudget]
  | cons n ns ih =>
    simp only [List.map_cons,trialListBudget,List.sum_cons,ih,actualNumberedTrial_grade,Nat.add_mul]
    omega

theorem templateSearch_succeeds_of_mem (label : NormalizedProbe (Fin (d+1)) → A)
    (l : List (CertificateTrial (NormalizedProbe (Fin (d+1))) A (TrialBatch A d)))
    (p : CertificateTrial (NormalizedProbe (Fin (d+1))) A (TrialBatch A d)) (hp : p∈l)
    (hr : (eval label p.2).isSome) : (eval label (scanTemplates (chartProbe 0) l)).isSome := by
  induction l with
  | nil => simp at hp
  | cons t ts ih =>
    rw [scanTemplates_eval_cons]
    rcases List.mem_cons.mp hp with rfl|hh
    · cases h : eval label p.2 with
      | none => simp [h] at hr
      | some r => simp
    · cases eval label t.2 <;> simp [ih hh]

theorem actualSearch_fixed_success_log_bound (μ : Fin (d+1) → ℝ)
    (label : NormalizedProbe (Fin (d+1)) → A) (η : ℝ)
    (hη : 0<η) (hμ : ∀ i, η≤μ i) (hμ1 : ∑ i,μ i=1)
    (l : RationalCertificateTemplate A d)
    (hfixed : ∀ᶠ T : ℕ in atTop, (eval (label ∘ chartProbe) (feasibilityCheckedTrial T l)).isSome) :
    ∃ C>0, ∀ᶠ T : ℕ in atTop,
      let trials := actualSearchTrials d T T A
      let run := scanTemplates (chartProbe 0) trials
      (eval label run).isSome ∧ expectedNormalizedProbeRounds μ label T run≤C*Real.log (2*(T:ℝ)) := by
  let n := Encodable.encode l
  have hdecode : decodeCertificateTemplate (A:=A) d n=some l := Encodable.encodek l
  let initialIds := List.range (n+1)
  let S := (initialIds.map (fun k ↦ numberedStaticCost d k A)).sum
  let B := (initialIds.map (fun k ↦ numberedChordCount d k A)).sum
  let C := (((S:ℝ)+2*(B:ℝ)*((d:ℝ)+3))/(Real.log 2*η))
  have hC : 0≤C := div_nonneg (by positivity) (mul_nonneg (Real.log_nonneg (by norm_num)) hη.le)
  refine ⟨C+1,by positivity,?_⟩
  filter_upwards [hfixed,eventually_ge_atTop (n+1)] with T hpass hT
  have hOne : 1≤T := by omega
  have hpref : initialIds <+: List.range T := by
    refine ⟨List.range' (n+1) (T-(n+1)),?_⟩
    have E := List.range'_append_1 (s:=0) (m:=n+1) (n:=T-(n+1))
    simpa only [zero_add,Nat.add_sub_of_le hT,← List.range_eq_range',initialIds] using E
  obtain ⟨rest,hrest⟩ := hpref
  let early := initialIds.map (actualNumberedTrial (A:=A) (d:=d) T)
  let later := rest.map (actualNumberedTrial (A:=A) (d:=d) T)
  have ha : (actualNumberedTrial (A:=A) (d:=d) T n)∈early :=
    List.mem_map_of_mem (List.mem_range.mpr (show n<n+1 by omega))
  have hsome : (eval label (actualNumberedTrial (A:=A) (d:=d) T n).2).isSome := by
    rwa [evaluate_numbered_trial label T n l hdecode]
  have hearly := templateSearch_succeeds_of_mem label early _ ha hsome
  have Hall : actualSearchTrials d T T A=early++later := by
    unfold actualSearchTrials early later
    exact (congrArg (List.map _) hrest.symm).trans (List.map_append ..)
  dsimp only
  rw [Hall]
  refine ⟨by rw [(scanTemplates_passing_prefix _ _ _ _ hearly).1]; exact hearly,?_⟩
  have hg := (actualSearch_budget_on_list (A:=A) (d:=d) T initialIds).le
  exact (fixed_shape_expected_exploration_logarithmic μ label η hη hμ hμ1
    (chartProbe 0) early later hearly T d S B hOne hg).trans
      (mul_le_mul_of_nonneg_right (by unfold C; linarith) (Real.log_nonneg (by
        have H : (1:ℝ)≤(T:ℝ) := by exact_mod_cast hOne
        linarith)))

#print axioms actualNumberedTrial_grade
#print axioms templateSearch_succeeds_of_mem
#print axioms actualSearch_fixed_success_log_bound
end JointPriorBiasPersuasion
