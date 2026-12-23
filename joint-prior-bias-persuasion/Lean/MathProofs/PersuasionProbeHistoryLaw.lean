import MathProofs.PersuasionProbePlanExecution
import MathProofs.PersuasionQueryPlanComposition

/-! Actual observable retry histories as a finite branching law. Each
new probe draws the state from the same prior, then the two-signal
Bernoulli transition at its current query. The finite terminal
expectation agrees exactly with the earlier time recurrence. -/
namespace JointPriorBiasPersuasion
open Set QueryPlan
universe uQ uY uR uI
variable {Q : Type uQ} {Y : Type uY} {R : Type uR}
variable {I : Type uI} [Fintype I]

namespace QueryPlan

def resultOfCursor : Cursor Q Y R → Option R
  | ⟨_, .done r⟩ => some r
  | ⟨_, .ask _ _⟩ => none

def faithfulReply (label : Q → Y) (p : Cursor Q Y R) (answer : Option Y) : Prop :=
  ∀ q a, currentQuery p=some q → answer=some a → a=label q

theorem eval_advance_faithful (label : Q → Y) (p : Cursor Q Y R) (answer : Option Y)
    (h : faithfulReply label p answer) : eval label (advance p answer).2=eval label p.2 := by
  rcases p with ⟨n,p⟩
  cases p with
  | done => cases n <;> cases answer <;> rfl
  | ask q next =>
    cases answer with
    | none => rfl
    | some y =>
      have hy : y=label q := h q y rfl rfl
      subst y
      rfl

theorem finish_returns_evaluated (label : Q → Y) (p : Cursor Q Y R) (r : R)
    (h : resultOfCursor p=some r) : eval label p.2=r := by
  rcases p with ⟨n,p⟩
  cases p <;> simpa [resultOfCursor,eval] using h

end QueryPlan

abbrev ProbeHistory (I : Type uI) := List (I × Bool)

def testedProbeProbability (q : NormalizedProbe I) (i : I) (b : Bool) : ℝ :=
  if b then q.val i else 1-q.val i

def stepProbeHistory (label : NormalizedProbe I → Y)
    (p : Cursor (NormalizedProbe I) Y R) (b : Bool) : Cursor (NormalizedProbe I) Y R :=
  advance p (if b then (currentQuery p).map label else none)

def recordProbeHistory (label : NormalizedProbe I → Y) :
    (p : Cursor (NormalizedProbe I) Y R) → ProbeHistory I → Cursor (NormalizedProbe I) Y R
  | p, [] => p
  | p, (_,b)::h => recordProbeHistory label (stepProbeHistory label p b) h

theorem eval_recordProbeHistory (label : NormalizedProbe I → Y) (p : Cursor (NormalizedProbe I) Y R)
    (h : ProbeHistory I) : eval label (recordProbeHistory label p h).2=eval label p.2 := by
  induction h generalizing p with
  | nil => rfl
  | cons e h ih =>
    rw [recordProbeHistory,ih]
    unfold stepProbeHistory
    apply eval_advance_faithful
    intro q a hq ha
    rw [hq] at ha
    cases e.2 <;> simp_all

theorem successful_history_returns_observable_plan_value (label : NormalizedProbe I → Y)
    (p : Cursor (NormalizedProbe I) Y R) (h : ProbeHistory I) (r : R)
    (hr : resultOfCursor (recordProbeHistory label p h)=some r) :
    r=eval label p.2 :=
  (finish_returns_evaluated label _ _ hr).symm.trans (eval_recordProbeHistory label p h)

def sampleProbeHistories (μ : I → ℝ) (label : NormalizedProbe I → Y) :
    ℕ → Cursor (NormalizedProbe I) Y R → (ProbeHistory I → ℝ) → ℝ
  | 0, _, f => f []
  | k+1, p, f =>
    ∑ i, μ i * match currentQuery p with
      | none => sampleProbeHistories μ label k p (fun h ↦ f ((i,false)::h))
      | some q => (1-q.val i)*sampleProbeHistories μ label k p (fun h ↦ f ((i,false)::h))+
        q.val i*sampleProbeHistories μ label k (stepProbeHistory label p true) (fun h ↦ f ((i,true)::h))

theorem sampleProbeHistories_congr (μ : I → ℝ) (label : NormalizedProbe I → Y)
    (n : ℕ) (p : Cursor (NormalizedProbe I) Y R) (f g : ProbeHistory I → ℝ)
    (h : ∀ x,x.length=n → f x=g x) :
    sampleProbeHistories μ label n p f=sampleProbeHistories μ label n p g := by
  induction n generalizing p f g with
  | zero => exact h [] rfl
  | succ n ih =>
    rw [sampleProbeHistories,sampleProbeHistories]
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    split
    · exact ih _ _ _ (fun x hx ↦ h _ (by simp [hx]))
    · rw [ih p (fun xs ↦ f ((i,false)::xs)) (fun xs ↦ g ((i,false)::xs)) (fun x hx ↦ h _ (by simp [hx])),
        ih (stepProbeHistory label p true) (fun xs ↦ f ((i,true)::xs)) (fun xs ↦ g ((i,true)::xs))
          (fun x hx ↦ h _ (by simp [hx]))]

theorem sampleProbeHistories_const (μ : I → ℝ) (hμ1 : ∑ i,μ i=1)
    (label : NormalizedProbe I → Y) (n : ℕ) (p : Cursor (NormalizedProbe I) Y R) (c : ℝ) :
    sampleProbeHistories μ label n p (fun _ ↦ c)=c := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [sampleProbeHistories]
    have h (i : I) :
        (match currentQuery p with
          | none => sampleProbeHistories μ label n p fun _ ↦ c
          | some q => (1-q.val i)*sampleProbeHistories μ label n p (fun _ ↦ c)+
              q.val i*sampleProbeHistories μ label n (stepProbeHistory label p true) (fun _ ↦ c))=c := by
      split <;> simp only [ih]
      ring
    simp_rw [h,← Finset.sum_mul,hμ1,one_mul]

def empiricalInputProduct (μ : I → ℝ) : ℕ → (List I → ℝ) → ℝ
  | 0, f => f []
  | n+1, f => ∑ i, μ i*empiricalInputProduct μ n (fun x ↦ f (i::x))

theorem input_marginal_unconditional (μ : I → ℝ) (label : NormalizedProbe I → Y)
    (n : ℕ) (p : Cursor (NormalizedProbe I) Y R) (f : List I → ℝ) :
    sampleProbeHistories μ label n p (fun h ↦ f (h.map Prod.fst)) =
      empiricalInputProduct μ n f := by
  induction n generalizing p f with
  | zero => rfl
  | succ n ih =>
    rw [sampleProbeHistories,empiricalInputProduct]
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    split
    · simpa only [List.map_cons] using ih p (fun h ↦ f (i::h))
    · simp only [List.map_cons]
      rw [ih p (fun h ↦ f (i::h)),ih (stepProbeHistory label p true) (fun h ↦ f (i::h))]
      ring

def usedProbeRounds (label : NormalizedProbe I → Y) :
    Cursor (NormalizedProbe I) Y R → ProbeHistory I → ℕ
  | _, [] => 0
  | p, (_,b)::h =>
    match currentQuery p with
    | none => 0
    | some _ => 1+usedProbeRounds label (stepProbeHistory label p b) h

theorem sampleProbeHistories_add (μ : I → ℝ) (label : NormalizedProbe I → Y)
    (n : ℕ) (p : Cursor (NormalizedProbe I) Y R) (f g : ProbeHistory I → ℝ) :
    sampleProbeHistories μ label n p (fun x ↦ f x+g x)=
      sampleProbeHistories μ label n p f+sampleProbeHistories μ label n p g := by
  induction n generalizing p f g with
  | zero => rfl
  | succ n ih =>
    rw [sampleProbeHistories,sampleProbeHistories,sampleProbeHistories,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    split <;> simp only [ih] <;> ring

theorem sampleProbeHistories_actual_rounds (μ : I → ℝ) (hμ1 : ∑ i,μ i=1)
    (label : NormalizedProbe I → Y) (n : ℕ) (p : Cursor (NormalizedProbe I) Y R) :
    sampleProbeHistories μ label n p (fun h ↦ (usedProbeRounds label p h:ℝ)) =
      expectedNormalizedProbeRounds μ label n p.2 := by
  induction n generalizing p with
  | zero => simp [sampleProbeHistories,usedProbeRounds,expectedNormalizedProbeRounds,expectedProbeRounds]
  | succ n ih =>
    rcases p with ⟨m,pa⟩
    cases pa with
    | done =>
      rw [sampleProbeHistories]
      simp only [currentQuery,usedProbeRounds,expectedNormalizedProbeRounds,expectedProbeRounds]
      simp [sampleProbeHistories_const μ hμ1]
    | @ask m q next =>
      rw [sampleProbeHistories,expectedNormalizedProbeRounds,expectedProbeRounds]
      simp only [currentQuery,usedProbeRounds,Nat.cast_add,Nat.cast_one]
      have hf : stepProbeHistory label (⟨m+1,.ask q next⟩ : Cursor (NormalizedProbe I) Y R) false=
          ⟨m+1,.ask q next⟩ := rfl
      have hs : stepProbeHistory label (⟨m+1,.ask q next⟩ : Cursor (NormalizedProbe I) Y R) true=
          ⟨m,next (label q)⟩ := rfl
      simp only [hf,hs,sampleProbeHistories_add,sampleProbeHistories_const μ hμ1,ih,
        expectedNormalizedProbeRounds]
      have hEq : ∀ f g : ℝ, (∑ i, μ i*((1-q.val i)*(1+f)+q.val i*(1+g))) =
          1+(1-signalMass μ q.val)*f+signalMass μ q.val*g := by
        intro f g
        calc
          _ = ∑ i, (μ i + (μ i-μ i*q.val i)*f + (μ i*q.val i)*g) := by
            apply Finset.sum_congr rfl
            intro i _
            ring
          _ = _ := by
            simp only [Finset.sum_add_distrib,← Finset.sum_mul,Finset.sum_sub_distrib,hμ1,signalMass]
      exact hEq _ _

#print axioms successful_history_returns_observable_plan_value
#print axioms input_marginal_unconditional
#print axioms sampleProbeHistories_actual_rounds
end JointPriorBiasPersuasion
