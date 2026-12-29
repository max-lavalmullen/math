import MathProofs.CorrelationGapBlockMinimumRatCertificate
namespace MathProofs.CorrelationGapBlockGridReduction
open MathProofs.CorrelationGapBlock
open Finset hiding expect
noncomputable section
set_option maxHeartbeats 0

def rewardI {n:ℕ}(roots:Fin n → Triple)(s:Fin n → ℤ)(x:Triple):ℤ:=
  if ∃i,x=roots i then ∑i,if x=roots i then s i else 0 else 1

def intCert {n:ℕ}(L:ℕ)(roots:Fin n → Triple)(s:Fin n → ℤ)(D k:ℤ)(a:Fin 4 → ℤ):Prop:=
  ∀i j l:Fin (L+1),i≤ j → j≤ l →
    D*rewardI roots s (i.val,j.val,l.val)≤
      k*(i.val:ℤ)*j.val*l.val+a 0+a 1*((i.val:ℤ)+j.val+l.val)+
      a 2*((i.val:ℤ)^2+(j.val:ℤ)^2+(l.val:ℤ)^2)+a 3*((i.val:ℤ)*j.val+(j.val:ℤ)*l.val+(l.val:ℤ)*i.val)

instance intCertDecidable {n:ℕ}(L:ℕ)(roots:Fin n → Triple)(s:Fin n → ℤ)(D k:ℤ)(a:Fin 4 → ℤ):
    Decidable (intCert L roots s D k a):=by unfold intCert;infer_instance

theorem rewardI_cast {n:ℕ}(roots:Fin n → Triple)(s:Fin n → ℤ)(x:Triple):
    (rewardI roots s x:ℚ)=rewardQ roots (fun i=>(s i:ℚ)) x:=by
  unfold rewardI rewardQ
  split_ifs
  · push_cast
    apply sum_congr rfl
    intro i _
    split_ifs <;> simp
  · norm_num

theorem intCert_to_rat {n:ℕ}{L:ℕ}(roots:Fin n → Triple)(s:Fin n → ℤ)(D k:ℤ)(a:Fin 4 → ℤ)
    (hD:0 < D)(H:intCert L roots s D k a):
    rationalCert L roots (fun i=>(s i:ℚ)) ((k:ℚ)/D) (fun i=>(a i:ℚ)/D):=by
  intro i j l ij jl
  have P:=H i j l ij jl
  have P':(D:ℚ)*(rewardI roots s (i.val,j.val,l.val):ℚ)≤
      (k:ℚ)*(i.val:ℚ)*j.val*l.val+a 0+a 1*((i.val:ℚ)+j.val+l.val)+
      a 2*((i.val:ℚ)^2+(j.val:ℚ)^2+(l.val:ℚ)^2)+a 3*((i.val:ℚ)*j.val+(j.val:ℚ)*l.val+(l.val:ℚ)*i.val):=by exact_mod_cast P
  rw [rewardI_cast] at P'
  have Q:0 < (D:ℚ):=by exact_mod_cast hD
  have E:(D:ℚ)*((k:ℚ)/D*(i.val:ℚ)*j.val*l.val+
      ∑b,(a b:ℚ)/D*featureQ (i.val,j.val,l.val) b)=
      (k:ℚ)*(i.val:ℚ)*j.val*l.val+a 0+a 1*((i.val:ℚ)+j.val+l.val)+
      a 2*((i.val:ℚ)^2+(j.val:ℚ)^2+(l.val:ℚ)^2)+a 3*((i.val:ℚ)*j.val+(j.val:ℚ)*l.val+(l.val:ℚ)*i.val):=by
    simp [featureQ,Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
    field_simp [Q.ne'] <;> ring
  rw [←E] at P'
  exact le_of_mul_le_mul_left P' Q

#print axioms intCert_to_rat
end
end MathProofs.CorrelationGapBlockGridReduction
