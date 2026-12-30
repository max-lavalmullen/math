import MathProofs.DecisionStoppingTimingHorizonErasure
namespace DecisionStoppingTiming.Horizon
open Finset
noncomputable section

def revealTimeMass (r:ℕ→ℝ):ℕ→ℝ
  | 0 => r 0
  | k+1 => r (k+1)-r k

theorem revealTimeMass_prefix (r:ℕ→ℝ) (k:ℕ):partialMass (revealTimeMass r) k=r k:=by
  induction k with
  | zero => simp [partialMass,revealTimeMass]
  | succ k ih =>
    unfold partialMass at *
    rw [sum_range_succ,ih]
    change r k+(r (k+1)-r k)=_
    ring

def nestedSignal (m:ℕ) (k:ℕ) (x:Fin 2×Fin (m+1)):Fin 3 :=
  if x.2.val≤k then ⟨x.1.val,by have H:=x.1.isLt;omega⟩ else 2
def nestedMass (r:ℕ→ℝ) (m:ℕ) (x:Fin 2×Fin (m+1)):ℝ:=revealTimeMass r x.2.val/2

theorem revealTimeMass_nonneg (r:ℕ→ℝ) (R:0≤r 0) (M:Monotone r) (k:ℕ):
    0≤revealTimeMass r k:=by
  cases k with
  | zero=>exact R
  | succ k=>exact sub_nonneg.mpr (M (by omega))

theorem nested_rank_sum (r:ℕ→ℝ) (m k:ℕ) :
    (∑ x:Fin (m+1),if x.val≤k then revealTimeMass r x.val else 0)=r (min k m):=by
  rw [Fin.sum_univ_eq_sum_range (fun i=>if i≤k then revealTimeMass r i else 0)]
  have E:(∑ i ∈ range (m+1),if i≤k then revealTimeMass r i else 0)=
      ∑ i ∈ range (min k m+1),revealTimeMass r i:=by
    rw [←sum_filter]
    congr 1
    ext i
    simp only [mem_filter,mem_range]
    omega
  rw [E]
  exact revealTimeMass_prefix r (min k m)

theorem nested_rank_total (r:ℕ→ℝ) (m:ℕ):
    (∑ x:Fin (m+1),revealTimeMass r x.val)=r m:=by
  rw [Fin.sum_univ_eq_sum_range]
  exact revealTimeMass_prefix r m

/-- The witness class is nonempty: one state-independent reveal time
with masses given by increments of the disclosure curve. -/
theorem nested_erasure_joint (r:ℕ→ℝ) (m:ℕ) (R:r m=1)
    (Constant:∀ k,r (min k m)=r k):
    ErasureJoint r (nestedMass r m) (nestedSignal m) (fun x=>x.1) := by
  intro k s v
  rw [Fintype.sum_prod_type]
  have E (x:Fin 2) (y:Fin (m+1)):
    (if x=s ∧ nestedSignal m k (x,y)=v then nestedMass r m (x,y) else 0)=
    (if x=s then (if nestedSignal m k (x,y)=v then nestedMass r m (x,y) else 0) else 0):=by
      by_cases H:x=s <;> simp [H]
  simp_rw [E]
  rw [show (∑ x:Fin 2,∑ y:Fin (m+1),if x=s then (if nestedSignal m k (x,y)=v then nestedMass r m (x,y) else 0) else 0)=
      ∑ y:Fin (m+1),if nestedSignal m k (s,y)=v then nestedMass r m (s,y) else 0 from by
      rw [sum_comm];apply sum_congr rfl;intro y _
      simp]
  have A: (∑ y:Fin (m+1), if y.val≤k then revealTimeMass r y.val/2 else 0)=r k/2:=by
    calc
      _ = (∑ y:Fin (m+1),if y.val≤k then revealTimeMass r y.val else 0)/2:=by
        rw [sum_div];apply sum_congr rfl;intro y _;split_ifs <;> ring
      _ = _ := by rw [nested_rank_sum,Constant]
  have Tot: (∑ y:Fin (m+1),revealTimeMass r y.val/2)=1/2:=by
    rw [←sum_div,nested_rank_total,R]
  have B: (∑ y:Fin (m+1), if y.val≤k then 0 else revealTimeMass r y.val/2)=(1-r k)/2:=by
    have Q:(∑ y:Fin (m+1), if y.val≤k then revealTimeMass r y.val/2 else 0)+
      (∑ y:Fin (m+1), if y.val≤k then 0 else revealTimeMass r y.val/2)=1/2:=by
      rw [←sum_add_distrib,←Tot]
      apply sum_congr rfl;intro y _;split_ifs <;> ring
    linarith only [A,Q]
  fin_cases s <;> fin_cases v <;> simp [eraseMass,nestedSignal,nestedMass] at * <;>
    first
    | exact A
    | exact B
    | (rw [←B];apply sum_congr rfl;intro y _;by_cases H:y.val≤k <;> simp [H,not_lt.mpr,lt_of_not_ge])
    | (apply sum_eq_zero;intro y _;by_cases H:y.val≤k <;> simp [H])

theorem nested_erasure_total (r:ℕ→ℝ) (m:ℕ) (R:r m=1):
    (∑ x:Fin 2×Fin (m+1),nestedMass r m x)=1:=by
  rw [Fintype.sum_prod_type]
  simp [nestedMass,←sum_div,nested_rank_total,R,Fin.sum_univ_two]
  <;> norm_num

theorem nested_erasure_nonneg (r:ℕ→ℝ) (m:ℕ) (R:0≤r 0) (MON:Monotone r)
    (x:Fin 2×Fin (m+1)):0≤nestedMass r m x:=by
  exact div_nonneg (revealTimeMass_nonneg r R MON x.2.val) (by norm_num)

theorem positive_support_sum {Ω:Type*} [Fintype Ω] (μ f:Ω→ℝ)
    (P:∀ x,0≤μ x) (Z:∀ x,μ x=0→f x=0):
    (∑ x:{y:Ω // 0<μ y},f x.val)=∑ x,f x:=by
  classical
  rw [←Finset.sum_subtype (univ.filter fun x=>0<μ x) (fun x=>by simp) f,sum_filter]
  apply sum_congr rfl
  intro x _
  by_cases H:0<μ x
  · simp [H]
  · have E:μ x=0:=by linarith [P x]
    simp [H,Z x E]

#print axioms nested_erasure_total
#print axioms positive_support_sum
#print axioms nested_erasure_joint
end
end DecisionStoppingTiming.Horizon
