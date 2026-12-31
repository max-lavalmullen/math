import MathProofs.DecisionStoppingAdviceShared
namespace DecisionStoppingAdvice
open Finset
noncomputable section
variable {q : ℕ}

/-- A uniform permutation of an arbitrary fixed set gives equal marginal
inclusion, including the empty set. -/
def permSubset (S : Finset (Fin q)) (p : Equiv.Perm (Fin q)) : Finset (Fin q) := S.image p

theorem permSubset_card (S : Finset (Fin q)) (p : Equiv.Perm (Fin q)) :
    (permSubset S p).card=S.card := card_image_of_injective _ p.injective

def subsetHit (S : Finset (Fin q)) (p : Equiv.Perm (Fin q)) (k : Fin q) : ℝ :=
    if k∈permSubset S p then 1 else 0

def swapSubset (k l : Fin q) : Equiv.Perm (Equiv.Perm (Fin q)) where
  toFun p := p.trans (Equiv.swap k l)
  invFun p := p.trans (Equiv.swap k l)
  left_inv p := by ext t; simp
  right_inv p := by ext t; simp

theorem subsetHit_swap (S : Finset (Fin q)) (k l : Fin q) (p : Equiv.Perm (Fin q)) :
    subsetHit S ((swapSubset k l) p) l=subsetHit S p k := by
  classical
  have T : l∈permSubset S ((swapSubset k l) p) ↔ k∈permSubset S p := by
    simp only [permSubset,mem_image]
    constructor
    · rintro ⟨z,hz,E⟩
      exact ⟨z,hz,by simpa [swapSubset] using congrArg (Equiv.swap k l) E⟩
    · rintro ⟨z,hz,E⟩
      exact ⟨z,hz,by simpa [swapSubset] using congrArg (Equiv.swap k l) E⟩
  simp [subsetHit,T]

theorem subsetHit_sum (S : Finset (Fin q)) (p : Equiv.Perm (Fin q)) :
    ∑ k,subsetHit S p k=(S.card:ℝ) := by
  classical
  unfold subsetHit
  rw [sum_ite,sum_const,sum_const_zero,add_zero]
  simp [permSubset_card]

theorem subset_probability (S : Finset (Fin q)) (k : Fin q) :
    (∑ p : Equiv.Perm (Fin q),subsetHit S p k)/(Fintype.card (Equiv.Perm (Fin q)):ℝ)=(S.card:ℝ)/q := by
  classical
  let K := Fintype.card (Equiv.Perm (Fin q))
  have KP : 0 < (K:ℝ) := by exact_mod_cast Fintype.card_pos
  have Q : 0 < (q:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt k.isLt)
  have H (l : Fin q) : (∑ p : Equiv.Perm (Fin q),subsetHit S p k)=∑ p,subsetHit S p l := by
    calc
      _ = ∑ p,subsetHit S ((swapSubset k l) p) l := by simp_rw [subsetHit_swap S k l]
      _ = _ := Equiv.sum_comp (swapSubset k l) (fun p=>subsetHit S p l)
  have T : (q:ℝ)*(∑ p : Equiv.Perm (Fin q),subsetHit S p k)=(K:ℝ)*(S.card:ℝ) := by
    calc
      _ = ∑ l : Fin q,∑ p : Equiv.Perm (Fin q),subsetHit S p k := by simp
      _ = ∑ l : Fin q,∑ p : Equiv.Perm (Fin q),subsetHit S p l := by apply sum_congr rfl;intro l _;exact H l
      _ = _ := by rw [sum_comm];simp [subsetHit_sum,K]
  change _/(K:ℝ)=_
  apply (div_eq_div_iff KP.ne' Q.ne').2
  linarith only [T]

def prefixSet (q k : ℕ) : Finset (Fin q) := univ.filter (fun i=>i.val<k)

theorem prefixSet_card (q k : ℕ) (H : k ≤ q) : (prefixSet q k).card=k := by
  classical
  let f : Fin k → Fin q := fun i=>Fin.castLE H i
  have I : Function.Injective f := by intro x y E;apply Fin.ext;exact congrArg (fun x : Fin q=>x.val) E
  have E : prefixSet q k=univ.image f := by
    ext i
    simp only [prefixSet,mem_filter,mem_univ,true_and,mem_image]
    constructor
    · intro hi; exact ⟨⟨i.val,hi⟩,Fin.ext rfl⟩
    · rintro ⟨j,rfl⟩;exact j.isLt
  rw [E,card_image_of_injective _ I];simp

theorem prefix_probability (q k : ℕ) (H : k ≤ q) (i : Fin q) :
    (∑ p : Equiv.Perm (Fin q),subsetHit (prefixSet q k) p i)/(Fintype.card (Equiv.Perm (Fin q)):ℝ)=(k:ℝ)/q := by
  rw [subset_probability,prefixSet_card q k H]

#print axioms prefix_probability
end
end DecisionStoppingAdvice
