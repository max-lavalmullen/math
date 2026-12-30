import MathProofs.DecisionStoppingTimingHorizonPayoff
namespace DecisionStoppingTiming.Horizon
open Finset DecisionStoppingTiming.General
noncomputable section
universe u
variable {X:Type u} [Fintype X]

def lastSignal : ∀ k,History X k→X
  | 0,x=>x
  | _+1,x=>x.2
def fixedStop (k:ℕ) : ∀ t,History X t→ℝ:=fun t _=>if t=k then 1 else 0
def fixedAction (a₀ a₁:ℕ→X→ℝ) : ∀ t,History X t→ℝ:=
  fun t x=>if a₀ t (lastSignal t x)≤a₁ t (lastSignal t x) then 1 else 0

theorem fixedStop_cumulative (k t:ℕ) (x:History X t):
    stopped (fixedStop k) t x=if k≤t then 1 else 0:=by
  induction t with
  | zero =>
    change (if 0=k then 1 else 0)=_
    by_cases H:k=0 <;> simp [H,eq_comm]
  | succ t ih =>
    change stopped (fixedStop k) t x.1+(if t+1=k then 1 else 0)=_
    rw [ih]
    by_cases H:k≤t
    · have A:t+1≠k:=by omega
      have B:k≤t+1:=by omega
      simp [H,A,B]
    · by_cases A:t+1=k
      · simp [H,A]
      · have B:¬k≤t+1:=by omega
        simp [H,A,B]

theorem fixedStop_reward (a₀ a₁:ℕ→X→ℝ) (j₀ j₁:∀ k,History X k→ℝ)
    (I₀:j₀ 0=a₀ 0) (I₁:j₁ 0=a₁ 0)
    (J₀:∀ k,Joint (j₀ k) (a₀ (k+1)) (fun x y=>j₀ (k+1) (x,y)))
    (J₁:∀ k,Joint (j₁ k) (a₁ (k+1)) (fun x y=>j₁ (k+1) (x,y)))
    (k:ℕ):
    policyReward j₀ j₁ (fixedStop k) (fixedAction a₀ a₁) k=bayes (a₀ k) (a₁ k):=by
  unfold policyReward fixedStop fixedAction bayes
  simp only [ite_true,one_mul]
  cases k with
  | zero =>
    rw [I₀,I₁]
    apply sum_congr rfl;intro x _
    change ((1-(if a₀ 0 x≤a₁ 0 x then 1 else 0))*a₀ 0 x+(if a₀ 0 x≤a₁ 0 x then 1 else 0)*a₁ 0 x)=_
    rcases le_total (a₀ 0 x) (a₁ 0 x) with H|H
    · simp [H,max_eq_right H]
    · by_cases L:a₀ 0 x≤a₁ 0 x
      · simp [L,max_eq_right L]
      · simp [L,max_eq_left H]
  | succ k =>
    change (∑ x:History X k×X,((1-(if a₀ (k+1) x.2≤a₁ (k+1) x.2 then 1 else 0))*j₀ (k+1) x+
      (if a₀ (k+1) x.2≤a₁ (k+1) x.2 then 1 else 0)*j₁ (k+1) x))=_
    rw [Fintype.sum_prod_type,sum_comm]
    apply sum_congr rfl;intro y _
    by_cases H:a₀ (k+1) y≤a₁ (k+1) y
    · simp [H,max_eq_right H,(J₁ k).2.2 y]
    · simp [H,max_eq_left (le_of_not_ge H),(J₀ k).2.2 y]

theorem fixedStop_actual (a₀ a₁:ℕ→X→ℝ) (j₀ j₁:∀ k,History X k→ℝ)
    (I₀:j₀ 0=a₀ 0) (I₁:j₁ 0=a₁ 0)
    (J₀:∀ k,Joint (j₀ k) (a₀ (k+1)) (fun x y=>j₀ (k+1) (x,y)))
    (J₁:∀ k,Joint (j₁ k) (a₁ (k+1)) (fun x y=>j₁ (k+1) (x,y)))
    (T:∀ k,mass (a₀ k)+mass (a₁ k)=1)
    (c:ℕ→ℝ) (k n:ℕ) (K:k≤n):
    netReward j₀ j₁ (fixedStop k) (fixedAction a₀ a₁) c n=
      bayes (a₀ k) (a₁ k)-c k:=by
  have P:stopProbability j₀ j₁ (fixedStop k) k=1:=by
    unfold stopProbability fixedStop
    simp only [ite_true,one_mul,sum_add_distrib]
    change mass (j₀ k)+mass (j₁ k)=1
    cases k with
    | zero => rw [I₀,I₁,T]
    | succ k =>
      change mass (fun x:History X k×X=>j₀ (k+1) x)+mass (fun x:History X k×X=>j₁ (k+1) x)=1
      have Q₀:mass (fun x:History X k×X=>j₀ (k+1) x)=mass (a₀ (k+1)):=by
        rw [product_mass,sum_comm]
        unfold mass
        apply sum_congr rfl;intro y _
        exact (J₀ k).2.2 y
      have Q₁:mass (fun x:History X k×X=>j₁ (k+1) x)=mass (a₁ (k+1)):=by
        rw [product_mass,sum_comm]
        unfold mass
        apply sum_congr rfl;intro y _
        exact (J₁ k).2.2 y
      rw [Q₀,Q₁,T]
  have R (i:ℕ) (H:i≠k):policyReward j₀ j₁ (fixedStop k) (fixedAction a₀ a₁) i=0:=by
    simp [policyReward,fixedStop,H]
  have S (i:ℕ) (H:i≠k):stopProbability j₀ j₁ (fixedStop k) i=0:=by
    simp [stopProbability,fixedStop,H]
  unfold netReward partialMass
  rw [sum_eq_single k, sum_eq_single k, fixedStop_reward _ _ _ _ I₀ I₁ J₀ J₁,P,mul_one]
  · intro i _ H;rw [S i H,mul_zero]
  · intro H;exact False.elim (H (mem_range.mpr (by omega)))
  · intro i _ H;exact R i H
  · intro H;exact False.elim (H (mem_range.mpr (by omega)))

#print axioms fixedStop_cumulative
#print axioms fixedStop_actual
end
end DecisionStoppingTiming.Horizon
