import MathProofs.DecisionStoppingAdvicePrivate
import Mathlib.GroupTheory.Perm.Basic
namespace DecisionStoppingAdvice
open Finset DecisionStoppingPathwiseTransfer
noncomputable section
variable {n m : ℕ}

def correct (E : Fin (n+1) → Fin (m+1) → ℝ)
    (D : Fin (m+1) → Fin (n+1) → ℝ) (k : Fin (n+1)) : ℝ :=
  ∑ z, E k z * D z k

theorem symmetric_risk (c : ℝ)
    (E : Fin (n+1) → Fin (m+1) → ℝ) (D : Fin (m+1) → Fin (n+1) → ℝ)
    (ES : ∀ k, ∑ z, E k z = 1) (DS : ∀ z, ∑ j, D z j = 1) (k : Fin (n+1)) :
    privateRisk c c E D k = c*(1-correct E D k) := by
  have H (j : Fin (n+1)) : feeGame c c j k = c*(1-if j=k then 1 else 0) := by
    rcases lt_trichotomy j k with h|h|h
    · simp [feeGame,h,ne_of_lt h]
    · subst j; simp [feeGame]
    · simp [feeGame,not_lt.mpr h.le,h,ne_of_gt h]
  have J (z : Fin (m+1)) : dateRisk c c (D z) k = c*(1-D z k) := by
    unfold dateRisk
    simp_rw [H]
    calc
      _ = c * (∑ j, (D z j - if j=k then D z j else 0)) := by
        rw [mul_sum];apply sum_congr rfl;intro j _;by_cases h:j=k <;> simp [h] <;> ring
      _ = _ := by simp [sum_sub_distrib,DS]
  unfold privateRisk correct
  simp_rw [J]
  calc
    _ = c * (∑ z, (E k z - E k z * D z k)) := by
      rw [mul_sum];apply sum_congr rfl;intro z _;ring
    _ = _ := by simp [sum_sub_distrib,ES]

theorem correct_sum_bound
    (E : Fin (n+1) → Fin (m+1) → ℝ) (D : Fin (m+1) → Fin (n+1) → ℝ)
    (EN : ∀ k z, 0 ≤ E k z) (ES : ∀ k, ∑ z, E k z = 1)
    (DN : ∀ z j, 0 ≤ D z j) (DS : ∀ z, ∑ j, D z j = 1) :
    ∑ k, correct E D k ≤ m+1 := by
  unfold correct
  rw [sum_comm]
  calc
    _ ≤ ∑ z : Fin (m+1), ∑ k : Fin (n+1), D z k := by
      apply sum_le_sum; intro z _
      apply sum_le_sum; intro k _
      have h : E k z ≤ 1 := by
        rw [←ES k]; exact single_le_sum (fun i _ => EN k i) (mem_univ z)
      simpa using mul_le_mul_of_nonneg_right h (DN z k)
    _ = _ := by simp [DS]

variable {U : Type*} [Fintype U]

def sharedRisk (c : ℝ) (π : U → ℝ) (E : U → Fin (n+1) → Fin (m+1) → ℝ)
    (D : U → Fin (m+1) → Fin (n+1) → ℝ) (k : Fin (n+1)) : ℝ :=
  ∑ u, π u * privateRisk c c (E u) (D u) k

theorem shared_symmetric_lower (c : ℝ) (C : 0 ≤ c)
    (π : U → ℝ) (E : U → Fin (n+1) → Fin (m+1) → ℝ)
    (D : U → Fin (m+1) → Fin (n+1) → ℝ)
    (PN : ∀ u, 0 ≤ π u) (PS : ∑ u, π u=1)
    (EN : ∀ u k z, 0 ≤ E u k z) (ES : ∀ u k, ∑ z, E u k z = 1)
    (DN : ∀ u z j, 0 ≤ D u z j) (DS : ∀ u z, ∑ j, D u z j = 1) :
    ∃ k, c*(1-(m+1:ℝ)/(n+1)) ≤ sharedRisk c π E D k := by
  classical
  have H : ∑ k : Fin (n+1), ∑ u, π u*correct (E u) (D u) k ≤ (m+1:ℝ) := by
    rw [sum_comm]
    simp_rw [←mul_sum]
    calc
      _ ≤ ∑ u, π u*(m+1:ℝ) := sum_le_sum fun u _ =>
        mul_le_mul_of_nonneg_left (correct_sum_bound (E u) (D u) (EN u) (ES u) (DN u) (DS u)) (PN u)
      _ = _ := by rw [←sum_mul,PS,one_mul]
  have J : ∃ k : Fin (n+1), (∑ u, π u * correct (E u) (D u) k) ≤ (m+1:ℝ)/(n+1) := by
    by_contra! h
    have W : ∑ k : Fin (n+1), (m+1:ℝ)/(n+1) < ∑ k : Fin (n+1), ∑ u, π u*correct (E u) (D u) k := by
      exact sum_lt_sum (fun k _ => (h k).le) ⟨0,mem_univ _,h 0⟩
    have R : (∑ _k : Fin (n+1), (m+1:ℝ)/(n+1)) = (m+1:ℝ) := by
      simp; field_simp
    rw [R] at W
    exact (not_lt_of_ge H) W
  obtain ⟨k,hk⟩ := J
  refine ⟨k,?_⟩
  have T : sharedRisk c π E D k = c*(1-∑ u, π u*correct (E u) (D u) k) := by
    unfold sharedRisk
    simp_rw [symmetric_risk c _ _ (ES _) (DS _)]
    calc
      _ = c*(∑ u, (π u - π u*correct (E u) (D u) k)) := by
        rw [mul_sum];apply sum_congr rfl;intro u _;ring
      _ = _ := by rw [sum_sub_distrib,PS]
  rw [T]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left hk 1) C

/-- Public seed is a uniformly random permutation, hidden from the
adversary at the time it chooses the type. It indexes a uniform codebook. -/
def permCode (H : m ≤ n) (p : Equiv.Perm (Fin (n+1))) (z : Fin (m+1)) : Fin (n+1) :=
  p (Fin.castLE (by omega) z)

theorem permCode_injective (H : m ≤ n) (p : Equiv.Perm (Fin (n+1))) :
    Function.Injective (permCode H p) := by
  intro x y h
  have T := p.injective h
  apply Fin.ext
  exact congrArg (fun x : Fin (n+1) => x.val) T

def book (H : m ≤ n) (p : Equiv.Perm (Fin (n+1))) : Finset (Fin (n+1)) :=
  univ.image (permCode H p)

theorem book_card (H : m ≤ n) (p : Equiv.Perm (Fin (n+1))) : (book H p).card = m+1 := by
  unfold book
  rw [card_image_of_injective _ (permCode_injective H p)]
  simp

def hit (H : m ≤ n) (p : Equiv.Perm (Fin (n+1))) (k : Fin (n+1)) : ℝ :=
  if k ∈ book H p then 1 else 0

theorem hit_sum (H : m ≤ n) (p : Equiv.Perm (Fin (n+1))) :
    ∑ k, hit H p k = (m+1:ℝ) := by
  classical
  have h : (∑ k : Fin (n+1), hit H p k) = ((book H p).card : ℝ) := by
    unfold hit
    rw [sum_ite, sum_const, sum_const_zero, add_zero]
    simp
  rw [h,book_card];norm_num

def swapCompose (k l : Fin (n+1)) : Equiv.Perm (Equiv.Perm (Fin (n+1))) where
  toFun p := p.trans (Equiv.swap k l)
  invFun p := p.trans (Equiv.swap k l)
  left_inv p := by ext t; simp
  right_inv p := by ext t; simp

theorem hit_swap (H : m ≤ n) (k l : Fin (n+1)) (p : Equiv.Perm (Fin (n+1))) :
    hit H ((swapCompose k l) p) l = hit H p k := by
  classical
  have T : l ∈ book H ((swapCompose k l) p) ↔ k ∈ book H p := by
    simp only [book,mem_image,mem_univ,true_and]
    constructor
    · rintro ⟨z,hz⟩
      refine ⟨z,?_⟩
      have hz' := congrArg (Equiv.swap k l) hz
      simpa [permCode,swapCompose] using hz'
    · rintro ⟨z,hz⟩
      refine ⟨z,?_⟩
      have hz' := congrArg (Equiv.swap k l) hz
      simpa [permCode,swapCompose] using hz'
  simp [hit,T]

theorem hit_mass_equal (H : m ≤ n) (k l : Fin (n+1)) :
    (∑ p : Equiv.Perm (Fin (n+1)), hit H p k) = ∑ p, hit H p l := by
  calc
    _ = ∑ p, hit H ((swapCompose k l) p) l := by simp_rw [hit_swap H k l]
    _ = _ := Equiv.sum_comp (swapCompose k l) (fun p=>hit H p l)

theorem hit_probability (H : m ≤ n) (k : Fin (n+1)) :
    (∑ p : Equiv.Perm (Fin (n+1)), hit H p k) /
      (Fintype.card (Equiv.Perm (Fin (n+1))) : ℝ) = (m+1:ℝ)/(n+1) := by
  classical
  let K := Fintype.card (Equiv.Perm (Fin (n+1)))
  have KP : 0 < (K:ℝ) := by exact_mod_cast Fintype.card_pos
  have N : 0 < (n+1:ℝ) := by positivity
  have T : (n+1:ℝ)*(∑ p : Equiv.Perm (Fin (n+1)), hit H p k) = (K:ℝ)*(m+1:ℝ) := by
    calc
      _ = ∑ l : Fin (n+1), ∑ p : Equiv.Perm (Fin (n+1)), hit H p k := by simp
      _ = ∑ l : Fin (n+1), ∑ p : Equiv.Perm (Fin (n+1)), hit H p l := by
        apply sum_congr rfl;intro l _;exact hit_mass_equal H k l
      _ = _ := by rw [sum_comm];simp [hit_sum,K] <;> ring
  change _/(K:ℝ) = _
  apply (div_eq_div_iff KP.ne' N.ne').2
  linarith only [T]

/-- Deterministic encoder selects the codebook index whenever the target
is in its book; otherwise the first index. -/
theorem book_exists (H : m ≤ n) (p : Equiv.Perm (Fin (n+1))) (k : Fin (n+1)) (h : k ∈ book H p) : ∃ z, permCode H p z=k := by
  obtain ⟨z,_,hz⟩ := mem_image.mp h
  exact ⟨z,hz⟩

def bookEncode (H : m ≤ n) (p : Equiv.Perm (Fin (n+1))) (k : Fin (n+1)) : Fin (m+1) :=
  if h : k ∈ book H p then Classical.choose (book_exists H p k h) else 0

theorem bookEncode_hit (H : m ≤ n) (p : Equiv.Perm (Fin (n+1))) (k : Fin (n+1)) :
    (if permCode H p (bookEncode H p k)=k then (1:ℝ) else 0)=hit H p k := by
  classical
  by_cases h : k ∈ book H p
  · have hh : permCode H p (bookEncode H p k)=k := by
      unfold bookEncode
      rw [dif_pos h]
      exact Classical.choose_spec (book_exists H p k h)
    simp [hit,h,hh]
  · have hh : ¬permCode H p (bookEncode H p k)=k := by
      intro eq
      exact h (mem_image.mpr ⟨_,mem_univ _,eq⟩)
    simp [hit,h,hh]

theorem shared_symmetric_upper (c : ℝ) (H : m ≤ n) :
    ∃ (π : Equiv.Perm (Fin (n+1)) → ℝ)
      (E : Equiv.Perm (Fin (n+1)) → Fin (n+1) → Fin (m+1) → ℝ)
      (D : Equiv.Perm (Fin (n+1)) → Fin (m+1) → Fin (n+1) → ℝ),
      (∀ u, 0 ≤ π u) ∧ (∑ u, π u=1) ∧
      (∀ u k z, 0 ≤ E u k z) ∧ (∀ u k, ∑ z, E u k z = 1) ∧
      (∀ u z j, 0 ≤ D u z j) ∧ (∀ u z, ∑ j, D u z j = 1) ∧
      ∀ k, sharedRisk c π E D k = c*(1-(m+1:ℝ)/(n+1)) := by
  classical
  let K := Fintype.card (Equiv.Perm (Fin (n+1)))
  have KP : 0 < (K:ℝ) := by exact_mod_cast Fintype.card_pos
  let π : Equiv.Perm (Fin (n+1)) → ℝ := fun _ => 1/(K:ℝ)
  let E : Equiv.Perm (Fin (n+1)) → Fin (n+1) → Fin (m+1) → ℝ :=
    fun p k z => if z=bookEncode H p k then 1 else 0
  let D : Equiv.Perm (Fin (n+1)) → Fin (m+1) → Fin (n+1) → ℝ :=
    fun p z j => if permCode H p z=j then 1 else 0
  have PN : ∀ u, 0 ≤ π u := by intro u; positivity
  have PS : ∑ u, π u=1 := by simp [π,K]
  have EN : ∀ u k z, 0 ≤ E u k z := by intro u k z; simp [E]; split <;> norm_num
  have ES : ∀ u k, ∑ z, E u k z = 1 := by intro u k; simp [E]
  have DN : ∀ u z j, 0 ≤ D u z j := by intro u z j; simp [D]; split <;> norm_num
  have DS : ∀ u z, ∑ j, D u z j = 1 := by intro u z; simp [D]
  refine ⟨π,E,D,PN,PS,EN,ES,DN,DS,fun k=>?_⟩
  have Q (p : Equiv.Perm (Fin (n+1))) : correct (E p) (D p) k = hit H p k := by
    unfold correct
    rw [sum_eq_single (bookEncode H p k)]
    · simpa [E,D] using bookEncode_hit H p k
    · intro z _ hz; simp [E,hz]
    · simp
  unfold sharedRisk
  simp_rw [symmetric_risk c _ _ (ES _) (DS _),Q]
  calc
    _ = c*(∑ p, (π p-π p*hit H p k)) := by rw [mul_sum];apply sum_congr rfl;intro p _;ring
    _ = c*(1-(∑ p, hit H p k)/(K:ℝ)) := by
      rw [sum_sub_distrib,PS];congr 2
      simp [π,←mul_sum];ring
    _ = _ := by rw [hit_probability H k]

#print axioms shared_symmetric_lower
#print axioms shared_symmetric_upper
end
end DecisionStoppingAdvice
