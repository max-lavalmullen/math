import MathProofs.OrderValueStrongAverage.BlockRank
import MathProofs.OrderValueStrongAverage.BlockFlow
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section

def wx (u v:ℕ)(choice:ℕ→ℕ→Bool)(a b:ℕ):ℚ:=
  if choice a b then cellWeight u v a b else 0
def wy (u v:ℕ)(choice:ℕ→ℕ→Bool)(a b:ℕ):ℚ:=
  if choice a b then 0 else cellWeight u v a b

def incomingAQ (u:ℕ)(β:ℕ→ℕ→ℚ)(a b:ℕ):ℚ:=
  if a<u then β (a+1) b*((a:ℚ)+1)/((a:ℚ)+b+1) else 0
def incomingBQ (v:ℕ)(β:ℕ→ℕ→ℚ)(a b:ℕ):ℚ:=
  if b<v then β a (b+1)*((b:ℚ)+1)/((a:ℚ)+b+1) else 0

def xCellCoeff {m:ℕ}(A C:Finset (Fin m))(choice:ℕ→ℕ→Bool)(a b:ℕ)(i:Fin m):ℚ:=
  wx A.card C.card choice a b *
    ((if i∈A then (a:ℚ)/A.card else 0)+(if i∈C then (b:ℚ)/C.card else 0))/((a:ℚ)+b)

def xCutCoeff {m:ℕ}(A C:Finset (Fin m))(choice:ℕ→ℕ→Bool)(i:Fin m):ℚ:=
  ∑ a∈range (A.card+1),∑ b∈range (C.card+1),xCellCoeff A C choice a b i

def yCutCoeff {m:ℕ}(A C:Finset (Fin m))(β:ℕ→ℕ→ℚ)(i:Fin m):ℚ:=
  ∑ a∈range (A.card+1),∑ b∈range (C.card+1),β a b*blockMaxCoeff A C a b i

theorem xCell_eval {m:ℕ}(A C:Finset (Fin m))(choice:ℕ→ℕ→Bool)(a b:ℕ)(x:Fin m→ℝ):
    (∑ i:Fin m,(xCellCoeff A C choice a b i:ℝ)*x i)=
      (wx A.card C.card choice a b:ℝ)*((a:ℝ)*average x A+(b:ℝ)*average x C)/((a:ℝ)+b):=by
  simp only [xCellCoeff,Rat.cast_div,Rat.cast_mul,Rat.cast_add,Rat.cast_natCast,apply_ite (fun x:ℚ=>(x:ℝ)),Rat.cast_zero]
  simp only [mul_add,add_mul,add_div,div_mul_eq_mul_div,sum_add_distrib,←sum_div,←mul_sum]
  have hA:∑ i:Fin m,(if i∈A then (a:ℝ)/(A.card:ℝ) else 0)*x i=
      (a:ℝ)/(A.card:ℝ)*(∑ i∈A,x i):=by
    simp only [ite_mul,zero_mul,←sum_filter]
    rw [filter_mem_eq_inter,univ_inter,mul_sum]
  have hC:∑ i:Fin m,(if i∈C then (b:ℝ)/(C.card:ℝ) else 0)*x i=
      (b:ℝ)/(C.card:ℝ)*(∑ i∈C,x i):=by
    simp only [ite_mul,zero_mul,←sum_filter]
    rw [filter_mem_eq_inter,univ_inter,mul_sum]
  simp only [mul_assoc,←mul_sum]
  rw [hA,hC]
  unfold average
  ring

theorem xCut_eval {m:ℕ}(A C:Finset (Fin m))(choice:ℕ→ℕ→Bool)(x:Fin m→ℝ):
    (∑ i:Fin m,(xCutCoeff A C choice i:ℝ)*x i)=
      rect A.card C.card (fun a b=>(wx A.card C.card choice a b:ℝ)*
        ((a:ℝ)*average x A+(b:ℝ)*average x C)/((a:ℝ)+b)):=by
  unfold xCutCoeff rect
  simp only [Rat.cast_sum,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro a ha
  rw [sum_comm]
  exact sum_congr rfl (fun b _=>xCell_eval A C choice a b x)

theorem yCut_eval {m:ℕ}(A C:Finset (Fin m))(β:ℕ→ℕ→ℚ)
    (F:ℝ→ℝ)(c:Fin m→NNReal)(B:ℝ)(order:∀ i∈A,∀ j∈C,j≥i)(sort:Antitone c):
    (∑ i:Fin m,(yCutCoeff A C β i:ℝ)*surplus F B (c i))=
      rect A.card C.card (fun a b=>(β a b:ℝ)*profileY F c B A C a b):=by
  unfold yCutCoeff rect
  simp only [Rat.cast_sum,Rat.cast_mul,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro a ha
  rw [sum_comm]
  apply sum_congr rfl
  intro b hb
  rw [profileY_rank F c B A C order sort a b (by have K:=mem_range.mp ha;omega) (by have K:=mem_range.mp hb;omega)]
  rw [mul_sum]
  apply sum_congr rfl
  intro i hi
  ring

theorem blockV_normalized {m:ℕ}{F:ℝ→ℝ}{c:Fin m→NNReal}{B:ℝ}
    (M:Recurrences F c B univ)(hF:StageShape F)(act:∀ i:Fin m,B≤F (c i))
    (A C:Finset (Fin m))(disj:Disjoint A C)(a b:ℕ)
    (ha:a≤A.card)(hb:b≤C.card)(pos:0<a+b):
    blockV M A C a b=profileY F c B A C a b+
      (a:ℝ)/((a:ℝ)+b)*blockV M A C (a-1) b+(b:ℝ)/((a:ℝ)+b)*blockV M A C a (b-1):=by
  have E:=blockV_step M hF (fun i _=>act i) A C (subset_univ _) (subset_univ _) disj a b ha hb pos
  have hp:0<(a:ℝ)+b:=by exact_mod_cast pos
  have h:(a:ℝ)+b≠0:=hp.ne'
  simp only [profileY,(show a+b≠0 by omega),if_false]
  field_simp
  linarith only [E]

/-- Every checked block-count cut bounds the total averaged clipped gap. -/
theorem count_cut_bound {m:ℕ}{F:ℝ→ℝ}{c:Fin m→NNReal}{B:ℝ}
    (M:Recurrences F c B univ)(hF:StageShape F)(muB:F 0≤B)
    (act:∀ i:Fin m,B≤F (c i))(sort:Antitone c)
    (A C:Finset (Fin m))(disj:Disjoint A C)(cover:A∪C=univ)
    (ane:A.Nonempty)(cne:C.Nonempty)(order:∀ i∈A,∀ j∈C,j≥i)
    (choice:ℕ→ℕ→Bool)(β:ℕ→ℕ→ℚ)
    (flow:∀ a≤A.card,∀ b≤C.card,0<a+b → β a b=
      wy A.card C.card choice a b+incomingAQ A.card β a b+incomingBQ C.card β a b):
    (∑ r∈range m,subsetAvg univ (r+1) (subsetG M))≤
      (∑ i:Fin m,(xCutCoeff A C choice i:ℝ)*deficit F B (c i))+
      (∑ i:Fin m,(yCutCoeff A C β i:ℝ)*surplus F B (c i)):=by
  have sz:A.card+C.card=m:=by rw [←card_union_of_disjoint disj,cover,card_univ,Fintype.card_fin]
  have S:=sum_all_blockAvg A C disj (subsetG M)
  rw [cover,sz] at S
  change _=rect A.card C.card (fun a b=>(cellWeight A.card C.card a b:ℝ)*blockG M A C a b) at S
  rw [S,xCut_eval,yCut_eval A C β F c B order sort]
  let V:=blockV M A C
  let Y:=profileY F c B A C
  let W(a b:ℕ):ℝ:=(wy A.card C.card choice a b:ℝ)
  let X(a b:ℕ):ℝ:=(wx A.card C.card choice a b:ℝ)*((a:ℝ)*xAvg F B c A+(b:ℝ)*xAvg F B c C)/((a:ℝ)+b)
  have H:=rect_le A.card C.card (fun a b=>(cellWeight A.card C.card a b:ℝ)*blockG M A C a b)
      (fun a b=>X a b+W a b*V a b) (by
        intro a ha b hb
        have wn:0≤(cellWeight A.card C.card a b:ℝ):=by exact_mod_cast weight_nonneg A.card C.card a b
        by_cases zz:a+b=0
        · have az:a=0:=by omega
          have bz:b=0:=by omega
          simp [az,bz,cellWeight,X,W,wx,wy]
        · by_cases ch:choice a b=true
          · have K:=blockG_le_x M hF muB (fun i _=>act i) A C (subset_univ _) (subset_univ _) disj ane cne a b ha hb (by omega)
            simp only [X,W,V,wx,wy,ch,if_true,Rat.cast_zero,zero_mul,add_zero]
            have L:=mul_le_mul_of_nonneg_left K wn
            simpa only [mul_div_assoc] using L
          · have K:=blockG_le_V M A C a b
            have cf:choice a b=false:=Bool.eq_false_of_not_eq_true ch
            simp [X,W,V,wx,wy,cf]
            exact mul_le_mul_of_nonneg_left K wn)
  have adj:=rect_adjoint A.card C.card (fun a b=>(β a b:ℝ)) W V Y
    (blockV_zero M muB A C) (by simp [Y,profileY])
    (fun a ha b hb pos=>blockV_normalized M hF act A C disj a b ha hb pos)
    (by intro a ha b hb pos
        have H:=congrArg (fun q:ℚ=>(q:ℝ)) (flow a ha b hb pos)
        simp only [Rat.cast_add] at H
        change (β a b:ℝ)=_ at H
        simpa [W,incomingAQ,incomingBQ,incomingA,incomingB,apply_ite (fun x:ℚ=>(x:ℝ)),Rat.cast_mul,Rat.cast_div,Rat.cast_add,Rat.cast_natCast] using H)
  rw [rect_add,adj] at H
  exact H

#print axioms count_cut_bound
end
end StrongAverage
end HeterogeneousSure
end OrderValue
