import MathProofs.OrderValueStrongAverage.StabilityBase
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section
set_option maxHeartbeats 0

def sparseInt (xs:List (Fin 88×ℤ))(i:Fin 88):ℤ :=
  (xs.map (fun p=>if i=p.1 then p.2 else 0)).sum

def sparsePair (xs:List (Fin 88×ℤ))(a:Fin 88→ℤ):ℤ :=
  (xs.map (fun p=>a p.1*p.2)).sum

theorem sparsePair_eq (xs:List (Fin 88×ℤ))(a:Fin 88→ℤ):
    sparsePair xs a=∑ j,a j*sparseInt xs j:=by
  induction xs with
  | nil=>simp [sparsePair,sparseInt]
  | cons p ps ih=>
    simp only [sparsePair,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]
    simp only [sparseInt,List.map_cons,List.sum_cons,mul_add,sum_add_distrib]
    congr 1
    rw [sum_eq_single p.1]
    · simp
    · intro j hj hjp; simp [hjp]
    · simp

def colValid (xs:List (Fin 88×ℤ))(d:ℕ)(i:Fin 88):Prop :=
  0<d ∧ ∀ j:Fin 88,rowAt j i=(sparseInt xs j:ℚ)/(d:ℚ)

theorem colValid_of_all (xs:List (Fin 88×ℤ))(d:ℕ)(i:Fin 88)(hd:0<d)
    (h:(List.finRange 88).all (fun j=>decide (rowAt j i=(sparseInt xs j:ℚ)/(d:ℚ)))=true):
    colValid xs d i:=by
  refine ⟨hd,?_⟩
  intro j
  exact of_decide_eq_true (List.all_eq_true.mp h j (by simp))

def invInt (xs:List ℤ)(j:Fin 88):ℤ := xs.getD j.val 0

def invCoeff (xs:List ℤ)(d:ℕ)(j:Fin 88):ℚ := (invInt xs j:ℚ)/(d:ℚ)

theorem rational_inverse_entry (xs:List ℤ)(d:ℕ)(hd:0<d)
    (col:List (Fin 88×ℤ))(e:ℕ)(k i:Fin 88)(hc:colValid col e i)
    (h:sparsePair col (invInt xs)=if k=i then (d:ℤ)*e else 0):
    ∑ j:Fin 88,invCoeff xs d j*rowAt j i=if k=i then 1 else 0:=by
  have E:sparsePair col (invInt xs)=∑ j,invInt xs j*sparseInt col j:=sparsePair_eq _ _
  have de:(d:ℚ)≠0:=by exact_mod_cast hd.ne'
  have ee:(e:ℚ)≠0:=by exact_mod_cast hc.1.ne'
  simp_rw [hc.2,invCoeff]
  have C: (∑ j:Fin 88,(invInt xs j:ℚ)*(sparseInt col j:ℚ))=(sparsePair col (invInt xs):ℚ):=by
    exact_mod_cast E.symm
  have K:(∑ j:Fin 88,(invInt xs j:ℚ)/(d:ℚ)*((sparseInt col j:ℚ)/(e:ℚ))) =
      (∑ j:Fin 88,(invInt xs j:ℚ)*(sparseInt col j:ℚ))/(d*e):=by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _=>by ring
  rw [K,C,h]
  split <;> push_cast <;> field_simp

theorem inverse_actual_entry (xs:List ℤ)(d:ℕ)(k:Fin 88)
    (h:∀ i:Fin 88,∑ j:Fin 88,invCoeff xs d j*rowAt j i=if k=i then 1 else 0)
    (v:Coord 42→ℝ):
    ∑ j:Fin 88,(invCoeff xs d j:ℝ)*dot (realRow j) v=
      dot (fun z=>liftScale z*(if k=reducedIndex z then 1 else 0)) v:=by
  simp_rw [←dot_smul]
  rw [←dot_sum]
  congr 1
  funext z
  simp_rw [realRow_lift _ z]
  have E:(∑ j:Fin 88,invCoeff xs d j*(liftScale z*rowAt j (reducedIndex z)))=
      liftScale z*(∑ j:Fin 88,invCoeff xs d j*rowAt j (reducedIndex z)):=by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _=>by ring
  rw [E,h]

theorem inverse_stability (xs:List ℤ)(d:ℕ)(k:Fin 88)(v:Coord 42→ℝ)
    (h:∀ i:Fin 88,∑ j:Fin 88,invCoeff xs d j*rowAt j i=if k=i then 1 else 0)
    (hw:∀ j:Fin 87, |invCoeff xs d ⟨j.val,by omega⟩|≤217086*reducedWeight j)
    (hrow:∀ j:Fin 87,dot (realRow ⟨j.val,by omega⟩) v≤0)
    (R η:ℝ)(r:dot rCoeff42 v=R)
    (gap:∑ j:Fin 87,(reducedWeight j:ℝ)*dot (realRow ⟨j.val,by omega⟩) v= -η):
    |dot (fun z=>liftScale z*(if k=reducedIndex z then 1 else 0)) v-(invCoeff xs d 87:ℝ)*R|≤217086*η:=by
  have H:=inverse_actual_entry xs d k h v
  rw [Fin.sum_univ_castSucc] at H
  have E:realRow (Fin.last 87)=rCoeff42:=by rfl
  rw [E,r] at H
  change (∑ j:Fin 87,(invCoeff xs d ⟨j.val,by omega⟩:ℝ)*dot (realRow ⟨j.val,by omega⟩) v)+(invCoeff xs d 87:ℝ)*R= _ at H
  have K:dot (fun z=>liftScale z*(if k=reducedIndex z then 1 else 0)) v-(invCoeff xs d 87:ℝ)*R =
      ∑ j:Fin 87,(invCoeff xs d ⟨j.val,by omega⟩:ℝ)*dot (realRow ⟨j.val,by omega⟩) v:=by
    linarith only [H]
  rw [K]
  calc
    _ ≤ ∑ j:Fin 87,|(invCoeff xs d ⟨j.val,by omega⟩:ℝ)*dot (realRow ⟨j.val,by omega⟩) v|:=Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j:Fin 87,217086*(-((reducedWeight j:ℝ)*dot (realRow ⟨j.val,by omega⟩) v)):=by
      apply Finset.sum_le_sum
      intro j hj
      rw [abs_mul,abs_of_nonpos (hrow j)]
      have A:|(invCoeff xs d ⟨j.val,by omega⟩:ℝ)|≤217086*(reducedWeight j:ℝ):=by exact_mod_cast hw j
      have T:=mul_le_mul_of_nonneg_right A (neg_nonneg.mpr (hrow j))
      linarith only [T]
    _ = _ :=by rw [←Finset.mul_sum,Finset.sum_neg_distrib,gap,neg_neg]

#print axioms sparsePair_eq
#print axioms rational_inverse_entry
#print axioms inverse_stability
end
end StrongAverage
end HeterogeneousSure
end OrderValue
