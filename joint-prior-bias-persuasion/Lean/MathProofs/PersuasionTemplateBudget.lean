import MathProofs.PersuasionProbePlanExecution

/-! A certificate search over a finite horizon-truncated enumerated list.
Every attempted template makes one real front-door query. A passing fixed
initial bounds the actual label count of the entire search, independent of
how many later templates were made available by the horizon. -/
namespace JointPriorBiasPersuasion
open Set
noncomputable section
universe uq uy ur us

namespace QueryPlan
variable {Q : Type uq} {Y : Type uy} {R : Type ur} {S : Type us}

def exactLabelCount (label : Q → Y) {n : ℕ} : QueryPlan Q Y R n → ℕ
  | .done _ => 0
  | .ask q next => exactLabelCount label (next (label q)) + 1

theorem exactLabelCount_le (label : Q → Y) {n : ℕ} (p : QueryPlan Q Y R n) :
    exactLabelCount label p ≤ n := by
  induction p with
  | done => simp [exactLabelCount]
  | ask q next ih =>
    exact Nat.succ_le_succ (ih (label q))

@[simp] theorem exactLabelCount_widen (label : Q → Y) (k : ℕ) {n : ℕ} (p : QueryPlan Q Y R n) :
    exactLabelCount label (widen k p) = exactLabelCount label p := by
  induction p with
  | done => rfl
  | ask q next ih => exact congrArg Nat.succ (ih (label q))

theorem exactLabelCount_cast (label : Q → Y) {n m : ℕ} (h : n=m) (p : QueryPlan Q Y R n) :
    exactLabelCount label (h ▸ p : QueryPlan Q Y R m) = exactLabelCount label p := by
  subst m
  rfl

theorem exactLabelCount_bind (label : Q → Y) {n m : ℕ} (p : QueryPlan Q Y R n)
    (f : R → QueryPlan Q Y S m) :
    exactLabelCount label (bind f p) =
      exactLabelCount label p + exactLabelCount label (f (eval label p)) := by
  induction p with
  | done => simp [bind,widenRight,eval,exactLabelCount,exactLabelCount_cast]
  | ask q next ih =>
    simp only [bind,eval,exactLabelCount,ih]
    omega

theorem expectedProbeRounds_le_exactLabelCount (test : Q → ℝ) (label : Q → Y) (η : ℝ)
    (hη : 0 < η) (hp : ∀ q, test q ∈ Icc η 1) (T n : ℕ) (p : QueryPlan Q Y R n) :
    expectedProbeRounds test label T p ≤ (exactLabelCount label p:ℝ)/η := by
  apply (le_div_iff₀ hη).mpr
  rw [mul_comm]
  induction T generalizing n with
  | zero => simp [expectedProbeRounds]
  | succ T ih =>
    cases p with
    | done => simp [expectedProbeRounds,exactLabelCount]
    | @ask n q next =>
      let k : ℝ := exactLabelCount label (next (label q))
      let s := test q
      have hs₀ : 0 ≤ s := hη.le.trans (hp q).1
      have hs₁ : 0 ≤ 1-s := sub_nonneg.mpr (hp q).2
      simp only [expectedProbeRounds,exactLabelCount,Nat.cast_add,Nat.cast_one]
      calc
        η * (1 + (1-s)*expectedProbeRounds test label T (.ask q next) +
            s*expectedProbeRounds test label T (next (label q))) =
          η + (1-s)*(η*expectedProbeRounds test label T (.ask q next)) +
              s*(η*expectedProbeRounds test label T (next (label q))) := by ring
        _ ≤ η + (1-s)*(k+1)+s*k :=
          add_le_add (add_le_add_left
            (mul_le_mul_of_nonneg_left (by simpa [k,exactLabelCount] using ih (n+1) (.ask q next)) hs₁) η)
            (mul_le_mul_of_nonneg_left (ih n (next (label q))) hs₀)
        _ ≤ k+1 := by
          have h := (hp q).1
          change η ≤ s at h
          nlinarith

end QueryPlan

open QueryPlan
variable {Q : Type uq} {Y : Type uy} {R : Type ur}

abbrev CertificateTrial (Q : Type uq) (Y : Type uy) (R : Type ur) :=
  Σ n, QueryPlan Q Y (Option R) n

def trialListBudget : List (CertificateTrial Q Y R) → ℕ
  | [] => 0
  | trial::more => trialListBudget more + (trial.1+1)

/-- The initial query is mandatory and its label is ignored. This excludes
zero-time infinite rejection even if every subsequent check fails. -/
def mandatoryStart (dummy : Q) (trial : CertificateTrial Q Y R) :
    QueryPlan Q Y (Option R) (trial.1+1) :=
  .ask dummy (fun _ => trial.2)

def scanTemplates (dummy : Q) : (ts : List (CertificateTrial Q Y R)) →
    QueryPlan Q Y (Option R) (trialListBudget ts)
  | [] => .done none
  | trial::more =>
    bind (fun a => match a with | some r => .done (some r) | none => scanTemplates dummy more)
      (mandatoryStart dummy trial)

theorem scanTemplates_eval_cons (dummy : Q) (label : Q → Y)
    (trial : CertificateTrial Q Y R) (ts : List (CertificateTrial Q Y R)) :
    eval label (scanTemplates dummy (trial::ts)) =
      (eval label trial.2).orElse (fun _ => eval label (scanTemplates dummy ts)) := by
  rw [scanTemplates,eval_bind]
  simp only [mandatoryStart,eval]
  cases eval label trial.2 <;> rfl

theorem scanTemplates_count_cons (dummy : Q) (label : Q → Y)
    (trial : CertificateTrial Q Y R) (ts : List (CertificateTrial Q Y R)) :
    exactLabelCount label (scanTemplates dummy (trial::ts)) =
      (exactLabelCount label trial.2 + 1) +
        if (eval label trial.2).isSome then 0 else
          exactLabelCount label (scanTemplates dummy ts) := by
  rw [scanTemplates,exactLabelCount_bind]
  simp only [mandatoryStart,eval,exactLabelCount]
  cases eval label trial.2 <;> rfl

theorem scanTemplates_passing_prefix (dummy : Q) (label : Q → Y)
    (initial suffix : List (CertificateTrial Q Y R))
    (h : (eval label (scanTemplates dummy initial)).isSome) :
    eval label (scanTemplates dummy (initial++suffix)) =
        eval label (scanTemplates dummy initial) ∧
      exactLabelCount label (scanTemplates dummy (initial++suffix)) =
        exactLabelCount label (scanTemplates dummy initial) := by
  induction initial with
  | nil => simp [scanTemplates,eval] at h
  | cons t ts ih =>
    simp only [List.cons_append,scanTemplates_eval_cons,scanTemplates_count_cons] at h ⊢
    cases ht : eval label t.2 with
    | none =>
      simp only [ht,Option.or_none,Option.isSome_none,Bool.false_eq_true,if_false] at h ⊢
      obtain ⟨hl,hc⟩ := ih h
      exact ⟨hl,congrArg _ hc⟩
    | some r => simp

theorem scanTemplates_expected_rounds_le_prefix
    (dummy : Q) (test : Q → ℝ) (label : Q → Y) (η : ℝ)
    (hη : 0 < η) (hp : ∀ q, test q ∈ Icc η 1)
    (initial suffix : List (CertificateTrial Q Y R))
    (h : (eval label (scanTemplates dummy initial)).isSome) (T : ℕ) :
    expectedProbeRounds test label T (scanTemplates dummy (initial++suffix)) ≤
      (trialListBudget initial:ℝ)/η := by
  refine (expectedProbeRounds_le_exactLabelCount test label η hη hp T _ _).trans ?_
  rw [(scanTemplates_passing_prefix dummy label initial suffix h).2]
  exact div_le_div_of_nonneg_right (by exact_mod_cast (exactLabelCount_le label
    (scanTemplates dummy initial))) hη.le

#print axioms QueryPlan.expectedProbeRounds_le_exactLabelCount
#print axioms scanTemplates_passing_prefix
#print axioms scanTemplates_expected_rounds_le_prefix

end
end JointPriorBiasPersuasion
