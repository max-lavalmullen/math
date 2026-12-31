import Mathlib
namespace DecisionCapacity
open Finset
noncomputable section
variable {K X A Z : Type} [Fintype K] [Fintype X] [Fintype A] [Fintype Z]
  [DecidableEq K] [DecidableEq X] [DecidableEq A] [DecidableEq Z]
  [Nonempty K] [Nonempty A] [Nonempty Z]

/-- W k x a is joint observation-weighted utility. No factorization or sign
restriction is needed for the finite Bayes reduction. -/
def payoff (W : K→X→A→ℝ) (E : X→Z→ℝ) (D : Z→A→ℝ) (k : K) : ℝ :=
  ∑ x,∑ z,∑ a,E x z*D z a*W k x a

def PurePlan (X Z A : Type) := (X→Z) × (Z→A)

def purePayoff (W : K→X→A→ℝ) (e : X→Z) (d : Z→A) (k : K) : ℝ :=
  ∑ x,W k x (d (e x))

def bayesTable (W : K→X→A→ℝ) (q : K→ℝ) (x : X) (a : A) : ℝ :=
  ∑ k,q k*W k x a

def bookValue (W : K→X→A→ℝ) (q : K→ℝ) (d : Z→A) : ℝ :=
  ∑ x, (univ.image (fun z=>bayesTable W q x (d z))).max' (by simp [univ_nonempty])

theorem book_score_dominates (W : K→X→A→ℝ) (q : K→ℝ) (d : Z→A) (x : X) (z : Z) :
    bayesTable W q x (d z)≤(univ.image (fun z=>bayesTable W q x (d z))).max' (by simp [univ_nonempty]) := by
  exact le_max' (univ.image (fun j=>bayesTable W q x (d j))) (bayesTable W q x (d z)) (mem_image.mpr ⟨z,mem_univ _,rfl⟩)

theorem book_attained (W : K→X→A→ℝ) (q : K→ℝ) (d : Z→A) :
    ∃ e : X→Z,∑ k,q k*purePayoff W e d k=bookValue W q d := by
  classical
  have H (x : X) : ∃ z : Z,bayesTable W q x (d z)=(univ.image (fun z=>bayesTable W q x (d z))).max' (by simp [univ_nonempty]) := by
    obtain ⟨z,_,h⟩:=mem_image.mp (max'_mem (univ.image (fun z=>bayesTable W q x (d z))) (by simp [univ_nonempty]))
    exact ⟨z,h⟩
  let e : X→Z := fun x=>Classical.choose (H x)
  refine ⟨e,?_⟩
  unfold purePayoff bookValue
  simp_rw [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun x _=>Classical.choose_spec (H x)

theorem pure_kernel_identity (W : K→X→A→ℝ) (e : X→Z) (d : Z→A) (k : K) :
    payoff W (fun x z=>if z=e x then 1 else 0) (fun z a=>if a=d z then 1 else 0) k=purePayoff W e d k := by
  classical
  unfold payoff purePayoff
  apply sum_congr rfl;intro x _
  rw [sum_eq_single (e x)]
  · simp only [if_pos rfl,one_mul];rw [sum_eq_single (d (e x))]
    · simp
    · intro a _ ha;simp [ha]
    · simp
  · intro z _ hz;simp [hz]
  · simp

theorem bayes_rearrange (W : K→X→A→ℝ) (q : K→ℝ) (E : X→Z→ℝ) (D : Z→A→ℝ) :
    (∑ k,q k*payoff W E D k)=∑ z,∑ a,D z a*(∑ x,E x z*bayesTable W q x a) := by
  unfold payoff bayesTable
  simp_rw [mul_sum]
  calc
    _ = ∑ x,∑ k,∑ z,∑ a,q k*(E x z*D z a*W k x a) := by rw [sum_comm]
    _ = ∑ x,∑ z,∑ k,∑ a,q k*(E x z*D z a*W k x a) := by
      apply sum_congr rfl;intro x _;rw [sum_comm]
    _ = ∑ z,∑ x,∑ k,∑ a,q k*(E x z*D z a*W k x a) := by rw [sum_comm]
    _ = ∑ z,∑ x,∑ a,∑ k,q k*(E x z*D z a*W k x a) := by
      apply sum_congr rfl;intro z _;apply sum_congr rfl;intro x _;rw [sum_comm]
    _ = ∑ z,∑ a,∑ x,∑ k,q k*(E x z*D z a*W k x a) := by
      apply sum_congr rfl;intro z _;rw [sum_comm]
    _ = _ := by
      apply sum_congr rfl;intro z _
      apply sum_congr rfl;intro a _
      apply sum_congr rfl;intro x _
      apply sum_congr rfl;intro k _;ring

/-- Exact priorwise upper envelope: random encoding and decoding do not improve
Bayes utility over an observation-selected message and finite pure decoder book. -/
theorem prior_book_bound (W : K→X→A→ℝ) (q : K→ℝ) (E : X→Z→ℝ) (D : Z→A→ℝ)
    (EN : ∀ x z,0≤E x z) (ES : ∀ x,∑ z,E x z=1)
    (DN : ∀ z a,0≤D z a) (DS : ∀ z,∑ a,D z a=1) :
    ∃ d : Z→A,∑ k,q k*payoff W E D k≤bookValue W q d := by
  classical
  let T : Z→A→ℝ := fun z a=>∑ x,E x z*bayesTable W q x a
  have H (z : Z) : ∃ a:A,∀ j,T z j≤T z a := by
    obtain ⟨a,_,ha⟩:=exists_max_image univ (T z) univ_nonempty
    exact ⟨a,fun j=>ha j (mem_univ _)⟩
  let d : Z→A := fun z=>Classical.choose (H z)
  have hd (z : Z) (a : A) : T z a≤T z (d z) := Classical.choose_spec (H z) a
  refine ⟨d,?_⟩
  rw [bayes_rearrange]
  change (∑ z,∑ a,D z a*T z a)≤_
  calc
    _ ≤ ∑ z,T z (d z) := by
      apply sum_le_sum;intro z _
      calc
        _ ≤ ∑ a,D z a*T z (d z) := sum_le_sum fun a _=>mul_le_mul_of_nonneg_left (hd z a) (DN z a)
        _ = _ := by rw [←sum_mul,DS,one_mul]
    _ = ∑ x,∑ z,E x z*bayesTable W q x (d z) := sum_comm
    _ ≤ _ := by
      unfold bookValue
      apply sum_le_sum;intro x _
      calc
        _ ≤ ∑ z,E x z*(univ.image (fun z=>bayesTable W q x (d z))).max' (by simp [univ_nonempty]) :=
          sum_le_sum fun z _=>mul_le_mul_of_nonneg_left (book_score_dominates W q d x z) (EN x z)
        _ = _ := by rw [←sum_mul,ES,one_mul]

#print axioms book_attained
#print axioms pure_kernel_identity
#print axioms prior_book_bound
end
end DecisionCapacity
