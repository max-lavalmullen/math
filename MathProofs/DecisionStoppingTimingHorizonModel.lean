import MathProofs.DecisionStoppingTimingPrefix
import MathProofs.DecisionStoppingTimingHorizon
namespace DecisionStoppingTiming.Horizon
open Finset DecisionStoppingTiming.General
noncomputable section
universe u
variable {X:Type u} [Fintype X]

def stopped (w:∀ k,History X k→ℝ):∀ k,History X k→ℝ
  | 0,x => w 0 x
  | k+1,x => stopped w k x.1+w (k+1) x

def certainty {A:Type*} [Fintype A] (j₀ j₁:A→ℝ):ℝ:=∑ x,|j₀ x-j₁ x|
def hitMass (j₀ j₁:∀ k,History X k→ℝ) (w:∀ k,History X k→ℝ) (k:ℕ):ℝ :=
  ∑ x,w k x*|j₀ k x-j₁ k x|
def stopProbability (j₀ j₁:∀ k,History X k→ℝ) (w:∀ k,History X k→ℝ) (k:ℕ):ℝ :=
  ∑ x,w k x*(j₀ k x+j₁ k x)

theorem certainty_identity {A:Type*} [Fintype A] (j₀ j₁:A→ℝ):
    certainty j₀ j₁=2*bayes j₀ j₁-(mass j₀+mass j₁):=by
  unfold certainty bayes mass
  rw [mul_sum,←sum_add_distrib,←sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  rcases le_total (j₀ x) (j₁ x) with H|H
  · rw [abs_of_nonpos (sub_nonpos.mpr H),max_eq_right H];ring
  · rw [abs_of_nonneg (sub_nonneg.mpr H),max_eq_left H];ring

theorem hit_nonneg_le_probability (j₀ j₁:∀ k,History X k→ℝ) (w:∀ k,History X k→ℝ)
    (k:ℕ) (A₀:∀ x,0≤j₀ k x) (A₁:∀ x,0≤j₁ k x) (W:∀ x,0≤w k x):
    0≤hitMass j₀ j₁ w k ∧ hitMass j₀ j₁ w k≤stopProbability j₀ j₁ w k:=by
  unfold hitMass stopProbability
  refine ⟨sum_nonneg (fun x _=>mul_nonneg (W x) (abs_nonneg _)),?_⟩
  apply sum_le_sum
  intro x _
  apply mul_le_mul_of_nonneg_left _ (W x)
  exact abs_le.mpr ⟨by linarith [A₀ x],by linarith [A₁ x]⟩

theorem stopped_nonneg (w:∀ k,History X k→ℝ) (W:∀ k x,0≤w k x)
    (k:ℕ) (x:History X k):0≤stopped w k x:=by
  induction k with
  | zero => exact W 0 x
  | succ k ih => exact add_nonneg (ih x.1) (W _ x)

/-- Actual cumulative stopped certainty is no larger than the certainty
of the whole prefix, even with randomized early decisions. -/
theorem stopped_certainty_transport (j₀ j₁:∀ k,History X k→ℝ)
    (w:∀ k,History X k→ℝ) (W:∀ k x,0≤w k x)
    (a₀ a₁:ℕ→X→ℝ) (J₀:∀ k,Joint (j₀ k) (a₀ (k+1)) (fun x y=>j₀ (k+1) (x,y)))
    (J₁:∀ k,Joint (j₁ k) (a₁ (k+1)) (fun x y=>j₁ (k+1) (x,y)))
    (n:ℕ):
    partialMass (hitMass j₀ j₁ w) n≤∑ x,stopped w n x*|j₀ n x-j₁ n x|:=by
  induction n with
  | zero => simp [partialMass,hitMass,stopped]
  | succ n ih =>
    unfold partialMass at *
    rw [sum_range_succ]
    unfold hitMass at *
    change (∑ k ∈ range (n+1),∑ x,w k x*|j₀ k x-j₁ k x|)+
      (∑ x:History X n×X,w (n+1) x*|j₀ (n+1) x-j₁ (n+1) x|)≤_
    have Tr: (∑ x,stopped w n x*|j₀ n x-j₁ n x|)≤
      ∑ z:History X n×X,stopped w n z.1*|j₀ (n+1) z-j₁ (n+1) z|:=by
      rw [Fintype.sum_prod_type]
      apply sum_le_sum
      intro x _
      simp only [Prod.fst]
      rw [←mul_sum]
      apply mul_le_mul_of_nonneg_left _ (stopped_nonneg w W n x)
      rw [←(J₀ n).2.1 x,←(J₁ n).2.1 x,←sum_sub_distrib]
      exact abs_sum_le_sum_abs _ _
    calc
      _ ≤ (∑ z:History X n×X,stopped w n z.1*|j₀ (n+1) z-j₁ (n+1) z|)+_ :=
        add_le_add_right (ih.trans Tr) _
      _ = _ := by
        change _ = ∑ z:History X n×X,(stopped w n z.1+w (n+1) z)*|j₀ (n+1) z-j₁ (n+1) z|
        simp_rw [add_mul,sum_add_distrib]

theorem stopped_probability_transport (j₀ j₁:∀ k,History X k→ℝ)
    (w:∀ k,History X k→ℝ)
    (a₀ a₁:ℕ→X→ℝ) (J₀:∀ k,Joint (j₀ k) (a₀ (k+1)) (fun x y=>j₀ (k+1) (x,y)))
    (J₁:∀ k,Joint (j₁ k) (a₁ (k+1)) (fun x y=>j₁ (k+1) (x,y)))
    (n:ℕ):
    partialMass (stopProbability j₀ j₁ w) n=∑ x,stopped w n x*(j₀ n x+j₁ n x):=by
  induction n with
  | zero => simp [partialMass,stopProbability,stopped]
  | succ n ih =>
    unfold partialMass at *
    rw [sum_range_succ,ih]
    unfold stopProbability
    change (∑ x,stopped w n x*(j₀ n x+j₁ n x))+
      (∑ x:History X n×X,w (n+1) x*(j₀ (n+1) x+j₁ (n+1) x))=_
    have Tr: (∑ x,stopped w n x*(j₀ n x+j₁ n x))=
      ∑ z:History X n×X,stopped w n z.1*(j₀ (n+1) z+j₁ (n+1) z):=by
      rw [Fintype.sum_prod_type]
      apply sum_congr rfl
      intro x _
      simp only [Prod.fst]
      rw [←mul_sum,sum_add_distrib,(J₀ n).2.1 x,(J₁ n).2.1 x]
    rw [Tr]
    change _ = ∑ z:History X n×X,(stopped w n z.1+w (n+1) z)*(j₀ (n+1) z+j₁ (n+1) z)
    simp_rw [add_mul,sum_add_distrib]

/-- Normalized actual Bayes stopping value, bounded relative to a deterministic
time benchmark b, for any common randomized stopping plan on a coherent tower. -/
theorem actual_horizon_upper (j₀ j₁:∀ k,History X k→ℝ)
    (w:∀ k,History X k→ℝ) (W:∀ k x,0≤w k x)
    (WS:∀ k x,stopped w k x≤1)
    (a₀ a₁:ℕ→X→ℝ) (J₀:∀ k,Joint (j₀ k) (a₀ (k+1)) (fun x y=>j₀ (k+1) (x,y)))
    (J₁:∀ k,Joint (j₁ k) (a₁ (k+1)) (fun x y=>j₁ (k+1) (x,y)))
    (A₀:∀ k x,0≤j₀ k x) (A₁:∀ k x,0≤j₁ k x)
    (n:ℕ) (N:0<n) (d:ℕ→ℝ) (D:∀ k,0≤d k) (D0:d 0=0) (b:ℝ)
    (B:∀ k,k≤n→certainty (j₀ k) (j₁ k)≤b+d k):
    partialMass (hitMass j₀ j₁ w) n-(∑ k ∈ range (n+1),d k*stopProbability j₀ j₁ w k)-b
      ≤ (n:ℝ)/(2*(n+1)):=by
  apply sharp_horizon_upper n N _ _ _ _ (fun k _=>hit_nonneg_le_probability _ _ _ k (A₀ k) (A₁ k) (W k)) (fun k _=>D k) D0
  intro k K
  apply (stopped_certainty_transport j₀ j₁ w W a₀ a₁ J₀ J₁ k).trans
  apply le_trans _ (B k K)
  unfold certainty
  apply sum_le_sum
  intro x _
  exact mul_le_of_le_one_left (abs_nonneg _) (WS k x)

#print axioms stopped_certainty_transport
#print axioms stopped_probability_transport
#print axioms actual_horizon_upper
end
end DecisionStoppingTiming.Horizon
