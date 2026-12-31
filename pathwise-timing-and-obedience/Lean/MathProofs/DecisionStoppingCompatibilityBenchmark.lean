import MathProofs.DecisionStoppingCompatibilityNested
namespace DecisionStoppingGeneralPayoff
noncomputable section
open Finset DecisionStoppingTiming.Horizon
variable {S Ω:Type} [Fintype S] [Nonempty S] [DecidableEq S] [Fintype Ω]

def eraseGuess (x:Option S) (a:S):ℝ:=match x with
  | none=>1/(Fintype.card S:ℝ)
  | some t=>if t=a then 1 else 0

theorem erase_guess_valid (x:Option S):
    (∀ a,0≤eraseGuess x a) ∧ (∑ a,eraseGuess x a)=1:=by
  cases x with
  | none=>
    constructor
    · intro a;exact div_nonneg (by norm_num) (by positivity)
    · simp [eraseGuess]
  | some t=>
    constructor
    · intro a;simp only [eraseGuess];split_ifs <;> norm_num
    · simp [eraseGuess]

theorem erase_guess_accuracy (r:ℕ→ℝ) (m:ℕ) (μ:Ω→ℝ) (P:∀ x,0<μ x)
    (Mass:∑ x,μ x=1) (sig:ℕ→Ω→Option S) (truth:Ω→S)
    (J:MultiErasureJoint r μ sig truth) (R:r m=1) (k:ℕ):
    (∑ x,μ x*eraseGuess (sig k x) (truth x))=r k+(1-r k)/(Fintype.card S:ℝ):=by
  have C:=(multi_erasure_support r m μ P sig truth J R).2
  have A(x:Ω):μ x*eraseGuess (sig k x) (truth x)=
      (if sig k x≠none then μ x else 0)+(if sig k x≠none then 0 else μ x/(Fintype.card S:ℝ)):=by
    cases E:sig k x with
    | none=>simp [eraseGuess,div_eq_mul_inv]
    | some t=>rw [C k x t E];simp [eraseGuess]
  simp_rw [A,sum_add_distrib]
  have E:(∑ x,if sig k x≠none then 0 else μ x/(Fintype.card S:ℝ))=
      (∑ x,if sig k x≠none then 0 else μ x)/(Fintype.card S:ℝ):=by
    rw [sum_div];apply sum_congr rfl;intro x _;split_ifs <;> simp
  rw [E]
  have T:(∑ x,if sig k x≠none then μ x else 0)+(∑ x,if sig k x≠none then 0 else μ x)=1:=by
    rw [←sum_add_distrib,←Mass];apply sum_congr rfl;intro x _;split_ifs <;> simp
  rw [multi_erasure_reveal r m μ P sig truth J R k] at T ⊢
  rw [show (∑ x,if sig k x≠none then 0 else μ x)=1-r k from by linarith]

theorem multi_erasure_restrict (r:ℕ→ℝ) (μ:Ω→ℝ) (P:∀ x,0≤μ x)
    (Mass:∑ x,μ x=1) (sig:ℕ→Ω→Option S) (truth:Ω→S)
    (J:MultiErasureJoint r μ sig truth):
    (∑ x:{y:Ω // 0<μ y},μ x.val)=1 ∧ MultiErasureJoint r
      (fun x:{y:Ω // 0<μ y}=>μ x.val) (fun k x=>sig k x.val) (fun x=>truth x.val):=by
  refine ⟨?_,?_⟩
  · rw [positive_support_sum μ μ P (fun _ H=>H),Mass]
  · intro k s v
    exact (positive_support_sum μ (fun x=>if truth x=s ∧ sig k x=v then μ x else 0) P
      (fun x Z=>by simp [Z])).trans (J k s v)

theorem erase_guess_accuracy_all_laws (r:ℕ→ℝ) (m:ℕ) (μ:Ω→ℝ) (P:∀ x,0≤μ x)
    (Mass:∑ x,μ x=1) (sig:ℕ→Ω→Option S) (truth:Ω→S)
    (J:MultiErasureJoint r μ sig truth) (R:r m=1) (k:ℕ):
    (∑ x,μ x*eraseGuess (sig k x) (truth x))=r k+(1-r k)/(Fintype.card S:ℝ):=by
  obtain ⟨T,K⟩:=multi_erasure_restrict r μ P Mass sig truth J
  have E:=positive_support_sum μ (fun x=>μ x*eraseGuess (sig k x) (truth x)) P
    (fun x Z=>by simp [Z])
  rw [←E]
  exact erase_guess_accuracy r m _ (fun x=>x.property) T _ _ K R k

/-- Normalized erasure curve yields identical fixed-date net payoffs
through the cutoff, and no higher payoff afterwards. -/
theorem scaled_erasure_benchmark (c:ℕ→ℝ) (m k:ℕ) (C0:c 0=0) (CM:Monotone c)
    (HC:2≤Fintype.card S):
    let r:=revealCurve (fun j=>c j/stateCap S) m
    r k+(1-r k)/(Fintype.card S:ℝ)-c k≤1-c m ∧
    (k ≤ m → r k+(1-r k)/(Fintype.card S:ℝ)-c k=1-c m):=by
  obtain ⟨P,_⟩:=stateCap_bounds (S:=S) HC
  have E:(Fintype.card S:ℝ)≠0:=by exact_mod_cast Fintype.card_ne_zero
  let d (j:ℕ):ℝ:=c j/stateCap S
  let r:=revealCurve d m
  change r k+(1-r k)/(Fintype.card S:ℝ)-c k≤1-c m ∧ _
  have H:r k+(1-r k)/(Fintype.card S:ℝ)=1-stateCap S+stateCap S*r k:=by unfold stateCap;ring
  have Q:stateCap S*r k=stateCap S-c m+c (min k m):=by
    unfold r revealCurve d
    field_simp [ne_of_gt P]
  rw [H,Q]
  refine ⟨by linarith [CM (min_le_left k m)],?_⟩
  intro K
  rw [min_eq_left K];ring

#print axioms erase_guess_valid
#print axioms erase_guess_accuracy_all_laws
#print axioms scaled_erasure_benchmark
end
end DecisionStoppingGeneralPayoff
