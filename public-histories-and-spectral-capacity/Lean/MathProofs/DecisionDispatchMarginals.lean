import MathProofs.DecisionDispatchSubsetTilt
namespace DecisionDispatch
open Finset
noncomputable section
variable {J Ω:Type} [Fintype J] [DecidableEq J] [Fintype Ω]
def marginalMatch (S:Finset J) (x y:J→Bool):ℝ :=
  ∏ i ∈ S,if x i=y i then (1:ℝ) else 0
theorem marginal_match_indicator (S:Finset J) (x y:J→Bool):
    marginalMatch S x y=if ∀ i∈S,x i=y i then 1 else 0 := by
  unfold marginalMatch
  by_cases H:∀ i∈S,x i=y i
  · rw [if_pos H];apply prod_eq_one;intro i hi;simp [H i hi]
  · rw [if_neg H]
    push_neg at H
    obtain ⟨i,hi,h⟩:=H
    exact prod_eq_zero hi (by simp [h])
theorem marginal_kernel (S:Finset J) (x y:J→Bool):
    (2:ℝ)^S.card*marginalMatch S x y=∑ T∈S.powerset,walsh T x*walsh T y := by
  unfold marginalMatch walsh
  rw [←prod_const,←prod_mul_distrib]
  have H(i:J):(2:ℝ)*(if x i=y i then 1 else 0)=1+bitSign (x i)*bitSign (y i):=by
    cases hx:x i <;> cases hy:y i <;> norm_num [hx,hy,bitSign]
  simp_rw [H,←prod_mul_distrib]
  exact prod_one_add S
def marginalUniform (μ:Ω→ℝ) (F:Ω→J→Bool) (k:ℕ):Prop :=
  ∀ S:Finset J,S.card≤k→∀ y:J→Bool,
    (2:ℝ)^S.card*(∑ ω,μ ω*marginalMatch S (F ω) y)=1
def momentsUniform (μ:Ω→ℝ) (F:Ω→J→Bool) (k:ℕ):Prop :=
  ∀ S:Finset J,S.Nonempty→S.card≤k→(∑ ω,μ ω*walsh S (F ω))=0
theorem marginal_expansion (μ:Ω→ℝ) (F:Ω→J→Bool) (S:Finset J) (y:J→Bool):
    (2:ℝ)^S.card*(∑ ω,μ ω*marginalMatch S (F ω) y)=
      ∑ T∈S.powerset,walsh T y*(∑ ω,μ ω*walsh T (F ω)) := by
  rw [mul_sum]
  calc
    _ = ∑ ω,μ ω*((2:ℝ)^S.card*marginalMatch S (F ω) y):=by
      apply sum_congr rfl;intro ω _;ring
    _ = _ := by
      simp_rw [marginal_kernel,mul_sum]
      rw [sum_comm]
      apply sum_congr rfl;intro T _
      apply sum_congr rfl;intro ω _;ring
theorem moments_imply_marginals (μ:Ω→ℝ) (F:Ω→J→Bool) (k:ℕ) (mass:∑ ω,μ ω=1)
    (H:momentsUniform μ F k):marginalUniform μ F k := by
  intro S hS y
  rw [marginal_expansion]
  rw [sum_eq_single ∅]
  · simp [walsh,mass]
  · intro T hT hn
    have M:=H T (nonempty_iff_ne_empty.mpr hn) ((card_le_card (mem_powerset.mp hT)).trans hS)
    rw [M,mul_zero]
  · simp
theorem marginals_imply_moments (μ:Ω→ℝ) (F:Ω→J→Bool) (k:ℕ)
    (H:marginalUniform μ F k):momentsUniform μ F k := by
  intro S hn hk
  let M(T:Finset J):ℝ:=∑ ω,μ ω*walsh T (F ω)
  have E(y:J→Bool):(∑ T∈S.powerset,walsh T y*M T)=1:=by
    rw [←marginal_expansion];exact H S hk y
  have L:(∑ y:J→Bool,uniformFacts y*walsh S y)=0 := by
    have W:=walsh_uniform_orthogonal S (∅:Finset J)
    simpa [walsh,nonempty_iff_ne_empty.mp hn] using W
  calc
    M S = ∑ T∈S.powerset, (if S=T then (1:ℝ) else 0)*M T:=by
      rw [sum_eq_single S]
      · simp
      · intro T _ ht;simp [Ne.symm ht]
      · simp
    _ = ∑ y:J→Bool,uniformFacts y*walsh S y*(∑ T∈S.powerset,walsh T y*M T):=by
      simp_rw [←walsh_uniform_orthogonal,mul_sum,sum_mul]
      rw [sum_comm]
      apply sum_congr rfl;intro y _
      apply sum_congr rfl;intro T _;ring
    _=0:=by simp_rw [E,mul_one];exact L
theorem marginal_moment_equivalence (μ:Ω→ℝ) (F:Ω→J→Bool) (k:ℕ) (mass:∑ ω,μ ω=1):
    marginalUniform μ F k↔momentsUniform μ F k :=
  ⟨marginals_imply_moments μ F k,moments_imply_marginals μ F k mass⟩
#print axioms marginal_match_indicator
#print axioms marginal_kernel
#print axioms marginal_expansion
#print axioms moments_imply_marginals
#print axioms marginals_imply_moments
#print axioms marginal_moment_equivalence
end
end DecisionDispatch
