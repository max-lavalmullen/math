import MathProofs.OrderValueRareActualEnvelope
import MathProofs.OrderValueRareFiniteScalarEquality

namespace OrderValue
open Finset
noncomputable section

private lemma weighted_eq_point {n : ℕ} (Y : Law n) (u v : Fin n → ℝ)
    (m : ∀ i, u i≤v i) (eq : (∑ i,Y.p i*u i) = (∑ i,Y.p i*v i))
    {i : Fin n} (pi : 0<Y.p i) : u i=v i := by
  have h : ∑ j, Y.p j*(v j-u j) = 0 := by
    simp only [mul_sub,Finset.sum_sub_distrib,eq,sub_self]
  have h0 (j : Fin n) (_ : j∈Finset.univ) : 0≤Y.p j*(v j-u j) :=
    mul_nonneg (Y.pp j) (sub_nonneg.mpr (m j))
  have E := (Finset.sum_eq_zero_iff_of_nonneg h0).mp h i (Finset.mem_univ i)
  exact sub_eq_zero.mp ((mul_eq_zero.mp E).resolve_left pi.ne') |>.symm

/-- Moment saturation leaves exactly the two shoulder levels on
positive-mass labels. The mass at the upper level is the tent weight. -/
theorem finite_shoulder_support {n : ℕ} (Y : Law n) {a e p : ℝ}
    (a1 : a<1) (ae : 0<a-e)
    (P : tailWeight Y=p)
    (F : tailGain Y=tailTent Y (a-e))
    (D : tailTent Y (a-e)=p*(a-e)/2)
    (W : stop Y a=finiteShoulderFloor a p e) (B : mu Y=stop Y a) :
    (∀ i, 0<Y.p i → Y.x i=a ∨ Y.x i=1+(a-e)/2) ∧
      (∑ i, if Y.x i=1+(a-e)/2 then Y.p i else 0)=p := by
  let u : Fin n → ℝ := fun i => if 1≤Y.x i then Y.x i else a
  let v : Fin n → ℝ := fun i => max (Y.x i) a
  have uv (i : Fin n) : u i≤v i := by
    dsimp [u,v]
    split <;> simp
  have es : (∑ i,Y.p i*u i)=∑ i,Y.p i*v i := by
    have t (i : Fin n) : Y.p i*u i =
        Y.p i*a+(1-a)*(if 1≤Y.x i then Y.p i else 0)+Y.p i*max 0 (Y.x i-1) := by
      dsimp [u]
      by_cases hi : 1≤Y.x i
      · rw [if_pos hi,if_pos hi,max_eq_right (sub_nonneg.mpr hi)]
        ring
      · rw [if_neg hi,if_neg hi,max_eq_left (sub_nonpos.mpr (le_of_not_ge hi))]
        ring
    simp_rw [t,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul]
    change (∑ i,Y.p i)*a+(1-a)*tailWeight Y+tailGain Y=stop Y a
    rw [Y.mass,one_mul,P,F,D,W]
    unfold finiteShoulderFloor
    ring
  have low (i : Fin n) (ip : 0<Y.p i) (ic : ¬ 1≤Y.x i) : Y.x i=a := by
    have H := weighted_eq_point Y u v uv es ip
    have M := weighted_eq_point Y Y.x v (fun j => le_max_left _ _) B ip
    simp only [u,v,if_neg ic] at H
    exact M.trans H.symm
  have high (i : Fin n) (ip : 0<Y.p i) (ic : 1≤Y.x i) : Y.x i=1+(a-e)/2 := by
    let d := a-e
    let t := fun j : Fin n => min (max 0 (Y.x j-1)) (max 0 (1+d-Y.x j))
    let k := fun j : Fin n => if 1≤Y.x j then d/2 else 0
    have tk (j : Fin n) : t j≤k j := by
      by_cases jh : 1≤Y.x j
      · dsimp [k,t]
        rw [if_pos jh, max_eq_right (sub_nonneg.mpr jh)]
        by_cases H : Y.x j-1≤d/2
        · exact (min_le_left _ _).trans H
        · refine (min_le_right _ _).trans (max_le (by linarith only [ae]) ?_)
          linarith only [lt_of_not_ge H]
      · dsimp [k,t]
        rw [if_neg jh,max_eq_left (sub_nonpos.mpr (le_of_not_ge jh))]
        exact min_le_left _ _
    have Q : (∑ j,Y.p j*t j)=∑ j,Y.p j*k j := by
      change tailTent Y (a-e)=∑ j,Y.p j*k j
      have A (j : Fin n) : Y.p j*k j=(if 1≤Y.x j then Y.p j else 0)*(d/2) := by
        dsimp [k]
        split <;> simp
      simp_rw [A,← Finset.sum_mul]
      change tailTent Y (a-e)=tailWeight Y*(d/2)
      rw [D,P]
      ring
    have E := weighted_eq_point Y t k tk Q ip
    change min (max 0 (Y.x i-1)) (max 0 (1+d-Y.x i)) = _ at E
    simp only [k,if_pos ic,max_eq_right (sub_nonneg.mpr ic)] at E
    have L := min_le_left (Y.x i-1) (max 0 (1+d-Y.x i))
    have R := min_le_right (Y.x i-1) (max 0 (1+d-Y.x i))
    rw [E] at L R
    have R' : d/2≤1+d-Y.x i := by
      rcases le_total 0 (1+d-Y.x i) with h|h
      · rwa [max_eq_right h] at R
      · rw [max_eq_left h] at R
        linarith only [R,ae]
    dsimp [d] at L R'
    linarith only [L,R']
  refine ⟨fun i hi => ?_,?_⟩
  · by_cases h : 1≤Y.x i
    · exact Or.inr (high i hi h)
    · exact Or.inl (low i hi h)
  · rw [←P]
    unfold tailWeight
    apply Finset.sum_congr rfl
    intro i _
    rcases lt_or_eq_of_le (Y.pp i) with ip|iz
    · have h : 1≤Y.x i ↔ Y.x i=1+(a-e)/2 := ⟨high i ip,fun z => by linarith only [z,ae]⟩
      simp [h]
    · simp [←iz]

#print axioms finite_shoulder_support
end
end OrderValue
