import MathProofs.OrderValueStrongAverage.PairAverage
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section
variable {α:Type*}[DecidableEq α] {F:ℝ→ℝ}{c:α→NNReal}{B:ℝ}{U:Finset α}

def blockV (M:Recurrences F c B U)(A C:Finset α)(a b:ℕ):ℝ:=
  pairAvg A C a b (fun S T=>subsetV M (S∪T))
def blockG (M:Recurrences F c B U)(A C:Finset α)(a b:ℕ):ℝ:=
  pairAvg A C a b (fun S T=>subsetG M (S∪T))
def blockY (F:ℝ→ℝ)(c:α→NNReal)(B:ℝ)(A C:Finset α)(a b:ℕ):ℝ:=
  pairAvg A C a b (fun S T=>F (top c (S∪T))-B)

theorem blockV_zero (M:Recurrences F c B U)(muB:F 0≤B)(A C:Finset α):
    blockV M A C 0 0=0:=by
  simp [blockV,pairAvg,subsetAvg_zero,subsetV_empty M muB]

theorem blockV_step (M:Recurrences F c B U)(hF:StageShape F)
    (act:∀ i∈U,B≤F (c i))(A C:Finset α)(hA:A⊆U)(hC:C⊆U)(disj:Disjoint A C)
    (a b:ℕ)(ha:a≤A.card)(hb:b≤C.card)(pos:0<a+b):
    ((a:ℝ)+b)*blockV M A C a b =
      ((a:ℝ)+b)*blockY F c B A C a b+
      (a:ℝ)*blockV M A C (a-1) b+(b:ℝ)*blockV M A C a (b-1):=by
  have E:=pairAvg_congr A C a b (fun S T=>((a:ℝ)+b)*subsetV M (S∪T))
      (fun S T=>((a:ℝ)+b)*(F (top c (S∪T))-B)+∑ i∈S∪T,subsetV M ((S∪T).erase i)) (by
        intro S hs T ht
        obtain ⟨ss,cs⟩:=mem_powersetCard.mp hs
        obtain ⟨tt,ct⟩:=mem_powersetCard.mp ht
        have su:(S∪T)⊆U:=union_subset (ss.trans hA) (tt.trans hC)
        have cd:(S∪T).card=a+b:=by rw [card_union_of_disjoint (disj.mono ss tt),cs,ct]
        have ne:(S∪T).Nonempty:=card_pos.mp (by omega)
        obtain ⟨i,hi⟩:=ne
        have active:B≤F (top c (S∪T)):=(act i (su hi)).trans (hF.mono (le_top c hi))
        have K:=subsetV_rec M (S∪T) su ⟨i,hi⟩ active
        simpa [cd,Nat.cast_add] using K)
  rw [pairAvg_mul,pairAvg_add,pairAvg_mul,pairAvg_union_delete A C disj a b ha hb] at E
  simpa only [blockV,blockY,add_assoc] using E

theorem blockG_le_V (M:Recurrences F c B U)(A C:Finset α)(a b:ℕ):
    blockG M A C a b≤blockV M A C a b:=by
  exact pairAvg_mono A C a b _ _ (fun S _ T _=>subsetG_le_V M (S∪T))

theorem blockG_le_x (M:Recurrences F c B U)(hF:StageShape F)(muB:F 0≤B)
    (act:∀ i∈U,B≤F (c i))(A C:Finset α)(hA:A⊆U)(hC:C⊆U)(disj:Disjoint A C)
    (ane:A.Nonempty)(cne:C.Nonempty)(a b:ℕ)(ha:a≤A.card)(hb:b≤C.card)(pos:0<a+b):
    blockG M A C a b≤((a:ℝ)*xAvg F B c A+(b:ℝ)*xAvg F B c C)/((a:ℝ)+b):=by
  have rp:0<(a:ℝ)+b:=by exact_mod_cast pos
  have K:=pairAvg_mono A C a b (fun S T=>subsetG M (S∪T))
      (fun S T=>((∑ i∈S,deficit F B (c i))+(∑ i∈T,deficit F B (c i)))/((a:ℝ)+b)) (by
        intro S hs T ht
        obtain ⟨ss,cs⟩:=mem_powersetCard.mp hs
        obtain ⟨tt,ct⟩:=mem_powersetCard.mp ht
        have su:(S∪T)⊆U:=union_subset (ss.trans hA) (tt.trans hC)
        have cd:(S∪T).card=a+b:=by rw [card_union_of_disjoint (disj.mono ss tt),cs,ct]
        have ne:(S∪T).Nonempty:=card_pos.mp (by omega)
        have H:=subsetG_le_x M hF muB (S∪T) su ne (fun i hi=>act i (su hi))
        unfold xAvg average at H
        rwa [sum_union (disj.mono ss tt),cd,Nat.cast_add] at H)
  simp only [div_eq_mul_inv,mul_comm _ (((a:ℝ)+b)⁻¹),pairAvg_mul,pairAvg_add,pairAvg_left A C a b hb,pairAvg_right A C a b ha] at K
  rw [subsetAvg_sum A ane a ha,subsetAvg_sum C cne b hb] at K
  simpa only [blockG,xAvg,div_eq_mul_inv,mul_comm _ (((a:ℝ)+b)⁻¹)] using K

#print axioms blockV_step
#print axioms blockG_le_x
end
end StrongAverage
end HeterogeneousSure
end OrderValue
