import MathProofs.OrderValueHeterogeneousSure.Main
import MathProofs.OrderValueHeterogeneousSure.RevealedRefined
namespace OrderValue
namespace HeterogeneousSure
open Finset
noncomputable section
variable {α:Type*}[DecidableEq α] {F:ℝ→ℝ}{c:α→NNReal}{B:ℝ}{U:Finset α}

def subsetV (M:Recurrences F c B U)(S:Finset α):ℝ:=((S.card:ℝ)+1)*(M.R S-B)
def subsetG (M:Recurrences F c B U)(S:Finset α):ℝ:=((S.card:ℝ)+1)*(M.R S-max B (M.H S))
def subsetD (M:Recurrences F c B U)(S:Finset α):ℝ:=((S.card:ℝ)+1)*((S.card:ℝ)+2)*(M.RB S-M.HB S)
def subsetE (M:Recurrences F c B U)(S:Finset α):ℝ:=((S.card:ℝ)+1)*((S.card:ℝ)+2)*(M.RB S-base F B)

variable (M:Recurrences F c B U)(hF:StageShape F)
theorem subsetV_empty (muB:F 0≤B):subsetV M ∅=0:=by simp [subsetV,r_empty M,max_eq_left muB]
theorem subsetD_empty (muB:F 0≤B):subsetD M ∅=0:=by simp [subsetD,rb_empty M muB,hb_empty M muB]
theorem subsetE_empty (muB:F 0≤B):subsetE M ∅=0:=by simp [subsetE,rb_empty M muB]

include hF in
theorem subsetG_le_x (muB:F 0≤B)(S:Finset α)(hs:S⊆U)(hne:S.Nonempty)(active:∀ i∈S,B≤F (c i)):
    subsetG M S≤xAvg F B c S:=by
  have K:=active_H_gap M hF muB S hs hne active
  have J:=mul_le_mul_of_nonneg_left (sub_le_sub_left (le_max_right B (M.H S)) (M.R S)) (by positivity:0≤(S.card:ℝ)+1)
  unfold subsetG
  exact J.trans K

theorem subsetG_le_V (S:Finset α):subsetG M S≤subsetV M S:=by
  unfold subsetG subsetV
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left (le_max_left B _) _) (by positivity)

theorem subsetV_rec (S:Finset α)(hs:S⊆U)(hne:S.Nonempty)(act:B≤F (top c S)):
    (S.card:ℝ)*subsetV M S=(S.card:ℝ)*(F (top c S)-B)+∑ i∈S,subsetV M (S.erase i):=by
  have r:=M.r_rec S hs
  rw [max_eq_right act] at r
  have W:(∑ i∈S,subsetV M (S.erase i))=(S.card:ℝ)*((∑ i∈S,M.R (S.erase i))-(S.card:ℝ)*B):=by
    calc
      _=∑ i∈S,(S.card:ℝ)*(M.R (S.erase i)-B):=by
        apply sum_congr rfl
        intro i hi
        unfold subsetV
        rw [card_erase_of_mem hi,Nat.cast_sub (card_pos.mpr hne),Nat.cast_one]
        ring
      _=_:=by rw [←mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul]
  rw [W]
  unfold subsetV
  nlinarith only [r]

include hF in
theorem subsetD_rec (bounds:∀ i∈U,(c i:ℝ)≤B)(S:Finset α)(hs:S⊆U)(hne:S.Nonempty):
    (S.card:ℝ)*subsetD M S=(S.card:ℝ)*subsetG M S+∑ i∈S,subsetD M (S.erase i):=by
  have r:=M.rb_rec S hs
  have h:=hb_rec_simple M hF bounds S hs
  have W:(∑ i∈S,subsetD M (S.erase i))=(S.card:ℝ)*((S.card:ℝ)+1)*((∑ i∈S,M.RB (S.erase i))-(∑ i∈S,M.HB (S.erase i))):=by
    calc
      _=∑ i∈S,(S.card:ℝ)*((S.card:ℝ)+1)*(M.RB (S.erase i)-M.HB (S.erase i)):=by
        apply sum_congr rfl
        intro i hi
        unfold subsetD
        rw [card_erase_of_mem hi,Nat.cast_sub (card_pos.mpr hne),Nat.cast_one]
        ring
      _=_:=by rw [←mul_sum,sum_sub_distrib]
  rw [W]
  unfold subsetD subsetG
  have E:((S.card:ℝ)+2)*(M.RB S-M.HB S)=M.R S-max B (M.H S)+(∑ i∈S,M.RB (S.erase i))-(∑ i∈S,M.HB (S.erase i)):=by linarith only [r,h]
  linear_combination ((S.card:ℝ)*((S.card:ℝ)+1))*E

theorem subsetE_rec (S:Finset α)(hs:S⊆U)(hne:S.Nonempty):
    (S.card:ℝ)*subsetE M S=(S.card:ℝ)*subsetV M S+∑ i∈S,subsetE M (S.erase i):=by
  have r:=M.rb_rec S hs
  have W:(∑ i∈S,subsetE M (S.erase i))=(S.card:ℝ)*((S.card:ℝ)+1)*((∑ i∈S,M.RB (S.erase i))-(S.card:ℝ)*base F B):=by
    calc
      _=∑ i∈S,(S.card:ℝ)*((S.card:ℝ)+1)*(M.RB (S.erase i)-base F B):=by
        apply sum_congr rfl
        intro i hi
        unfold subsetE
        rw [card_erase_of_mem hi,Nat.cast_sub (card_pos.mpr hne),Nat.cast_one]
        ring
      _=_:=by rw [←mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul]
  rw [W]
  unfold subsetE subsetV
  have E:((S.card:ℝ)+2)*(M.RB S-base F B)=M.R S-B+(∑ i∈S,M.RB (S.erase i))-(S.card:ℝ)*base F B:=by
    unfold base
    linarith only [r]
  linear_combination ((S.card:ℝ)*((S.card:ℝ)+1))*E

theorem deficit_surplus_mu (hF:StageShape F) {t:ℝ}(t0:0≤t):
    deficit F B t+surplus F B t≤F 0:=by
  unfold deficit surplus
  linarith only [hF.upper t t0,le_max_left t (F 0)]

theorem deficit_mu_B (t:ℝ):deficit F B t+F 0≤B:=by
  unfold deficit
  linarith only [le_max_right t (F 0)]

#print axioms subsetV_rec
#print axioms subsetD_rec
#print axioms subsetE_rec
end
end HeterogeneousSure
end OrderValue
