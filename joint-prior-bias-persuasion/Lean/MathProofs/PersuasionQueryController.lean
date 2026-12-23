import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic
import MathProofs.PersuasionProbeBudget

/-! The receiver's label algorithm is a rational query plan, not a procedure
that receives the unknown real exit parameter.  Failed attempts at a probe
retry the same query without consuming the remaining label budget. -/
namespace JointPriorBiasPersuasion

universe uq uy ur us
inductive QueryPlan (Q : Type uq) (Y : Type uy) (R : Type ur) : ℕ → Type (max uq uy ur)
  | done {n : ℕ} : R → QueryPlan Q Y R n
  | ask {n : ℕ} : Q → (Y → QueryPlan Q Y R n) → QueryPlan Q Y R (n+1)

namespace QueryPlan
variable {Q : Type uq} {Y : Type uy} {R : Type ur} {S : Type us}

def widen (k : ℕ) {n : ℕ} : QueryPlan Q Y R n → QueryPlan Q Y R (k+n)
  | .done r => .done r
  | .ask q next => .ask q fun a ↦ widen k (next a)

def widenRight (k : ℕ) {n : ℕ} (p : QueryPlan Q Y R n) : QueryPlan Q Y R (n+k) :=
  Nat.add_comm k n ▸ widen k p

def bind {n m : ℕ} (f : R → QueryPlan Q Y S m) :
    QueryPlan Q Y R n → QueryPlan Q Y S (m+n)
  | .done (n := n) r => widenRight n (f r)
  | .ask q next => .ask q fun a ↦ bind f (next a)

def eval (respond : Q → Y) {n : ℕ} : QueryPlan Q Y R n → R
  | .done r => r
  | .ask q next => eval respond (next (respond q))

@[simp] theorem eval_widen (respond : Q → Y) (k : ℕ) {n : ℕ} (p : QueryPlan Q Y R n) :
    eval respond (widen k p) = eval respond p := by
  induction p with
  | done => rfl
  | ask q next ih => exact ih (respond q)

theorem eval_cast (respond : Q → Y) {n m : ℕ} (h : n=m) (p : QueryPlan Q Y R n) :
    eval respond (h ▸ p : QueryPlan Q Y R m) = eval respond p := by
  subst m
  rfl

theorem eval_bind (respond : Q → Y) {n m : ℕ} (p : QueryPlan Q Y R n) (f : R → QueryPlan Q Y S m) :
    eval respond (bind f p) = eval respond (f (eval respond p)) := by
  induction p with
  | done => simp [bind,eval,widenRight,eval_cast]
  | ask q next ih => exact ih (respond q)

abbrev Cursor (Q : Type uq) (Y : Type uy) (R : Type ur) := Σ n, QueryPlan Q Y R n

def currentQuery : Cursor Q Y R → Option Q
  | ⟨_, .done _⟩ => none
  | ⟨_, .ask q _⟩ => some q

def advance : Cursor Q Y R → Option Y → Cursor Q Y R
  | ⟨n, .done r⟩, _ => ⟨n, .done r⟩
  | ⟨n+1, .ask q next⟩, none => ⟨n+1, .ask q next⟩
  | ⟨n+1, .ask _ next⟩, some answer => ⟨n, next answer⟩

def charged : Cursor Q Y R → Option Y → ℕ
  | ⟨_, .ask _ _⟩, some _ => 1
  | _, _ => 0

theorem retry_same (p : Cursor Q Y R) : advance p none = p := by
  rcases p with ⟨_, p⟩
  cases p <;> simp [advance]

theorem advance_conserves_budget (p : Cursor Q Y R) (a : Option Y) :
    (advance p a).1 + charged p a = p.1 := by
  rcases p with ⟨_, p⟩
  cases p <;> cases a <;> simp [advance,charged]

def after (p : Cursor Q Y R) : List (Option Y) → Cursor Q Y R
  | [] => p
  | a::as => after (advance p a) as

def used (p : Cursor Q Y R) : List (Option Y) → ℕ
  | [] => 0
  | a::as => charged p a + used (advance p a) as

theorem pathwise_budget_identity (p : Cursor Q Y R) (answers : List (Option Y)) :
    (after p answers).1 + used p answers = p.1 := by
  induction answers generalizing p with
  | nil => simp [after,used]
  | cons k ks ih =>
    simp only [after,used]
    have H := ih (advance p k)
    have J := advance_conserves_budget p k
    omega

theorem pathwise_at_most (p : Cursor Q Y R) (answers : List (Option Y)) :
    used p answers ≤ p.1 := by
  have h := pathwise_budget_identity p answers
  omega

end QueryPlan

def rationalBisection {Q : Type uq} (query : ℚ → Q) (lo hi : ℚ) :
    (n : ℕ) → QueryPlan Q Bool (ℚ × ℚ) n
  | 0 => .done (lo,hi)
  | n+1 => .ask ((query) ((lo+hi)/2)) fun answer ↦
      if answer then rationalBisection query ((lo+hi)/2) hi n
      else rationalBisection query lo ((lo+hi)/2) n

theorem rationalBisection_width {Q : Type uq} (query : ℚ → Q) (respond : Q → Bool) (lo hi : ℚ) (n : ℕ) :
    let out := QueryPlan.eval respond (rationalBisection query lo hi n)
    out.2-out.1=(hi-lo)/2^n := by
  induction n generalizing lo hi with
  | zero => simp [rationalBisection,QueryPlan.eval]
  | succ n ih =>
      simp only [rationalBisection,QueryPlan.eval]
      split
      · rw [ih,pow_succ,← div_div]
        ring
      · rw [ih,pow_succ,← div_div]
        ring

theorem rationalBisection_straddles {Q : Type uq} (query : ℚ → Q) (respond : Q → Bool) (r : ℝ)
    (hy : ∀ s : ℚ, (s:ℝ) < r → respond (query s)=true)
    (hn : ∀ s : ℚ, r < (s:ℝ) → respond (query s)=false)
    (lo hi : ℚ) (hlo : (lo:ℝ) ≤ r) (hhi : r ≤ (hi:ℝ)) (n : ℕ) :
    let out := QueryPlan.eval respond (rationalBisection query lo hi n)
    (out.1:ℝ) ≤ r ∧ r ≤ (out.2:ℝ) := by
  induction n generalizing lo hi with
  | zero => exact ⟨hlo,hhi⟩
  | succ n ih =>
      simp only [rationalBisection,QueryPlan.eval]
      split
      · rename_i h
        have hm : (((lo+hi)/2:ℚ):ℝ) ≤ r := by
          by_contra! hr
          have h' := hn _ hr
          simp [h'] at h
        exact ih _ _ hm hhi
      · rename_i h
        have hm : r ≤ (((lo+hi)/2:ℚ):ℝ) := by
          by_contra! hr
          exact h (hy _ hr)
        exact ih _ _ hlo hm

def horizonBisectionQueries (d T : ℕ) : ℕ :=
  (d+3) * (Nat.log2 (T+1)+1)

theorem horizonBisection_precision (d T : ℕ) :
    (1:ℝ) / 2^(horizonBisectionQueries d T) ≤ ((T+1:ℕ):ℝ)⁻¹ ^ (d+3) := by
  have hb : (((T+1:ℕ):ℝ)) ≤ (2:ℝ)^(Nat.log2 (T+1)+1) := by
    exact_mod_cast (Nat.lt_log2_self (n:=T+1)).le
  have hpos : (0:ℝ) < ((T+1:ℕ):ℝ) := by positivity
  have hk := pow_le_pow_left₀ hpos.le hb (d+3)
  rw [one_div,horizonBisectionQueries,mul_comm,pow_mul,inv_pow]
  exact inv_anti₀ (pow_pos hpos _) hk

theorem horizonBisection_logarithmic (d T : ℕ) :
    (horizonBisectionQueries d T:ℝ) ≤ ((d:ℝ)+3) * (Real.log (2*((T+1:ℕ):ℝ)) / Real.log 2) := by
  have hb : (2:ℝ)^(Nat.log2 (T+1)) ≤ ((T+1:ℕ):ℝ) := by
    exact_mod_cast Nat.log2_self_le (n:=T+1) (by omega)
  have hlog : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have ht : (0:ℝ) < ((T+1:ℕ):ℝ) := by positivity
  have hk := Real.log_le_log (by positivity : (0:ℝ)<(2:ℝ)^(Nat.log2 (T+1))) hb
  rw [Real.log_pow] at hk
  rw [horizonBisectionQueries,Nat.cast_mul,Nat.cast_add,Nat.cast_add]
  push_cast at ht hk ⊢
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (le_div_iff₀ hlog).2
  rw [Real.log_mul (by norm_num : (2:ℝ)≠0) ht.ne']
  linarith

#print axioms QueryPlan.pathwise_at_most
#print axioms rationalBisection_width
#print axioms rationalBisection_straddles
#print axioms horizonBisection_precision
#print axioms horizonBisection_logarithmic

end JointPriorBiasPersuasion
