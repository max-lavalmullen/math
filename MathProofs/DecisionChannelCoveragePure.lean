import MathProofs.DecisionChannelCoverage
namespace DecisionChannelCoverage
open Finset
noncomputable section
variable {G Z : Type} [Fintype G] [DecidableEq G] [Nonempty G]
  [Fintype Z] [DecidableEq Z] [Nonempty Z]

def pureMass (S : G→G→Prop) [DecidableRel S] (d : Z→G) (e : G→Z) (k : G) : ℝ :=
  ∑ x, if S k x ∧ d (e x)=k then 1 else 0

theorem pureMass_sum (S : G→G→Prop) [DecidableRel S] (d : Z→G) (e : G→Z) :
    (∑ k,pureMass S d e k)=∑ x : G,if S (d (e x)) x then 1 else 0 := by
  classical
  unfold pureMass
  rw [sum_comm]
  apply sum_congr rfl;intro x _
  rw [sum_eq_single (d (e x))]
  · simp
  · intro k _ hk;simp [Ne.symm hk]
  · simp

theorem pure_coverage_achieve (S : G→G→Prop) [DecidableRel S] (d : Z→G) :
    ∃ e : G→Z, (∑ k,pureMass S d e k)=coverCount S d := by
  classical
  let e : G→Z := fun x=>if H : bookCovers S d x then Classical.choose H else Classical.choice inferInstance
  refine ⟨e,?_⟩
  rw [pureMass_sum]
  unfold coverCount
  have H (x : G) : S (d (e x)) x ↔ bookCovers S d x := by
    constructor
    · intro h;exact ⟨e x,h⟩
    · intro h;unfold e;rw [dif_pos h];exact Classical.choose_spec h
  simp_rw [H]
  simp

theorem pureMass_kernel (S : G→G→Prop) [DecidableRel S] (d : Z→G) (e : G→Z) (k : G) :
    successMass (fun k x=>if S k x then 1 else 0)
      (fun x z=>if z=e x then 1 else 0) (fun z j=>if d z=j then 1 else 0) k=pureMass S d e k := by
  classical
  unfold successMass pureMass
  apply sum_congr rfl;intro x _
  rw [sum_eq_single (e x)]
  · by_cases H : S k x <;> by_cases K : d (e x)=k <;> simp [H,K]
  · intro z _ hz;simp [hz]
  · simp

#print axioms pureMass_sum
#print axioms pure_coverage_achieve
#print axioms pureMass_kernel
end
end DecisionChannelCoverage
