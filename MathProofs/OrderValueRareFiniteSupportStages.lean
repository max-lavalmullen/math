import MathProofs.OrderValueRareFiniteSupport

namespace OrderValue
open Finset
noncomputable section

theorem finite_two_point_stages {n : ℕ} (X : Law n) {a b : ℝ} (h : a<b)
    (sup : ∀ i, 0<X.p i → X.x i=a ∨ X.x i=b) :
    stop X a=mu X ∧ stop X b=b ∧
      stop X a+stop X b=2*stop X ((a+b)/2) := by
  have step (i : Fin n) :
      X.p i*max (X.x i) a=X.p i*X.x i ∧
      X.p i*max (X.x i) b=X.p i*b ∧
      X.p i*max (X.x i) a+X.p i*max (X.x i) b=2*(X.p i*max (X.x i) ((a+b)/2)) := by
    rcases lt_or_eq_of_le (X.pp i) with pp|z
    · rcases sup i pp with e|e
      · rw [e,max_self,max_eq_right h.le,max_eq_right (by linarith only [h])]
        constructor
        · rfl
        constructor
        · rfl
        · ring
      · rw [e,max_self,max_eq_left h.le,max_eq_left (by linarith only [h])]
        constructor
        · rfl
        constructor
        · rfl
        · ring
    · simp [←z]
  have A : stop X a=mu X := Finset.sum_congr rfl (fun i _ => (step i).1)
  have B : stop X b=∑ i,X.p i*b := Finset.sum_congr rfl (fun i _ => (step i).2.1)
  have C : (∑ i, (X.p i*max (X.x i) a+X.p i*max (X.x i) b))=
      ∑ i, 2*(X.p i*max (X.x i) ((a+b)/2)) := Finset.sum_congr rfl (fun i _ => (step i).2.2)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at C
  rw [← Finset.sum_mul,X.mass,one_mul] at B
  exact ⟨A,B,C⟩

theorem finite_two_point_mean {n : ℕ} (X : Law n) {a b q : ℝ} (h : a<b)
    (sup : ∀ i, 0<X.p i → X.x i=a ∨ X.x i=b)
    (mass : (∑ i, if X.x i=b then X.p i else 0)=q) :
    mu X = a+(b-a)*q := by
  have E (i : Fin n) : X.p i*X.x i=X.p i*a+(b-a)*(if X.x i=b then X.p i else 0) := by
    rcases lt_or_eq_of_le (X.pp i) with pp|z
    · rcases sup i pp with e|e
      · rw [e,if_neg h.ne]
        ring
      · rw [e,if_pos rfl]
        ring
    · simp [←z]
  unfold mu
  simp_rw [E,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_mul,X.mass,mass,one_mul]

#print axioms finite_two_point_stages
end
end OrderValue
