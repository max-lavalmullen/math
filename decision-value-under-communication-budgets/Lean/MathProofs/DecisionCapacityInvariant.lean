import MathProofs.DecisionCapacityMinimax
namespace DecisionCapacity
open Finset
noncomputable section
variable {G Z : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
  [Fintype Z] [DecidableEq Z] [Nonempty Z]

def uniformPrior : G→ℝ := fun _=>1/(Fintype.card G:ℝ)

theorem uniformPrior_ok : PriorOK (uniformPrior (G:=G)) := by
  have P : (0:ℝ)<Fintype.card G:=by exact_mod_cast Fintype.card_pos
  exact ⟨fun k=>by unfold uniformPrior;positivity,by simp [uniformPrior,P.ne']⟩

theorem purePayoff_translate (W : G→G→G→ℝ)
    (INV : ∀ k x a u,W k x (a+u)=W (k-u) (x-u) a)
    (e : G→Z) (d : Z→G) (u k : G) :
    purePayoff W (fun x=>e (x-u)) (fun z=>d z+u) k=purePayoff W e d (k-u) := by
  unfold purePayoff
  simp_rw [INV]
  exact Equiv.sum_comp (Equiv.subRight u) (fun x=>W (k-u) x (d (e x)))

theorem uniform_seed_book_achieve (W : G→G→G→ℝ)
    (INV : ∀ k x a u,W k x (a+u)=W (k-u) (x-u) a)
    (d : Z→G) :
    SharedPass (Z:=Z) W (bookValue W uniformPrior d) := by
  classical
  obtain ⟨e,H⟩:=book_attained W uniformPrior d
  let π : G→ℝ := uniformPrior
  let E : G→G→Z→ℝ := fun u x z=>if z=e (x-u) then 1 else 0
  let D : G→Z→G→ℝ := fun u z a=>if a=d z+u then 1 else 0
  obtain ⟨PN,PS⟩:=uniformPrior_ok (G:=G)
  refine ⟨G,inferInstance,π,E,D,PN,PS,?_,?_,?_,?_,fun k=>?_⟩
  · intro u x z;unfold E;split <;> norm_num
  · intro u x;simp [E]
  · intro u z a;unfold D;split <;> norm_num
  · intro u z;simp [D]
  · unfold E D
    simp_rw [pure_kernel_identity,purePayoff_translate W INV]
    have J : (∑ u,π u*purePayoff W e d (k-u))=∑ j,uniformPrior j*purePayoff W e d j := by
      unfold π uniformPrior
      exact Equiv.sum_comp (Equiv.subLeft k) (fun j=>1/(Fintype.card G:ℝ)*purePayoff W e d j)
    rw [J,H]

theorem invariant_capacity_iff_uniform (W : G→G→G→ℝ)
    (INV : ∀ k x a u,W k x (a+u)=W (k-u) (x-u) a) (v : ℝ) :
    SharedPass (Z:=Z) W v ↔ ∃ d:Z→G,v≤bookValue W uniformPrior d := by
  constructor
  · intro EX; exact (shared_pass_iff_prior W v).1 EX uniformPrior uniformPrior_ok
  · rintro ⟨d,hd⟩
    obtain ⟨U,I,π,E,D,PN,PS,EN,ES,DN,DS,H⟩:=uniform_seed_book_achieve W INV d
    exact ⟨U,I,π,E,D,PN,PS,EN,ES,DN,DS,fun k=>hd.trans (H k)⟩

theorem invariant_capacity_attained (W : G→G→G→ℝ)
    (INV : ∀ k x a u,W k x (a+u)=W (k-u) (x-u) a) :
    ∃ v,SharedPass (Z:=Z) W v ∧ (∀ w,SharedPass (Z:=Z) W w→w≤v) ∧
      (∃ d:Z→G,v=bookValue W uniformPrior d) := by
  classical
  obtain ⟨d,_,H⟩:=exists_max_image univ (fun d:Z→G=>bookValue W uniformPrior d) univ_nonempty
  refine ⟨_,uniform_seed_book_achieve W INV d,?_,⟨d,rfl⟩⟩
  intro w EX
  obtain ⟨d',hd'⟩:=(invariant_capacity_iff_uniform W INV w).1 EX
  exact hd'.trans (H d' (mem_univ _))

def invariantWeighted (ν L : G→ℝ) (k x a : G) : ℝ := ν (x-k)*L (a-k)

theorem invariantWeighted_invariant (ν L : G→ℝ) (k x a u:G) :
    invariantWeighted ν L k x (a+u)=invariantWeighted ν L (k-u) (x-u) a := by
  unfold invariantWeighted;congr 1 <;> congr 1 <;> abel

#print axioms uniform_seed_book_achieve
#print axioms invariant_capacity_iff_uniform
#print axioms invariant_capacity_attained
#print axioms invariantWeighted_invariant
end
end DecisionCapacity
