import MathProofs.OrderValueHeterogeneousSure.Recurrence
namespace OrderValue
namespace HeterogeneousSure
open Finset
noncomputable section
variable {α:Type*} [DecidableEq α]
variable {F:ℝ→ℝ}{c:α→NNReal}{B:ℝ}{U:Finset α}
variable (M:Recurrences F c B U)(hF:StageShape F)

def xAvg (F:ℝ→ℝ)(B:ℝ)(c:α→NNReal)(S:Finset α):ℝ:=average (fun i=>deficit F B (c i)) S
def yAvg (F:ℝ→ℝ)(B:ℝ)(c:α→NNReal)(S:Finset α):ℝ:=average (fun i=>surplus F B (c i)) S
def base (F:ℝ→ℝ)(B:ℝ):ℝ:=(F B+B)/2

theorem hb_empty (muB:F 0≤B):M.HB ∅=base F B:=by
  have E:=M.hb_rec ∅ (empty_subset U)
  rw [h_empty] at E
  simp [max_eq_left muB] at E
  unfold base
  linarith
theorem rb_empty (muB:F 0≤B):M.RB ∅=base F B:=by
  have E:=M.rb_rec ∅ (empty_subset U)
  rw [r_empty] at E
  simp [max_eq_left muB] at E
  unfold base
  linarith

theorem r_singleton (muB:F 0≤B)(i:α)(hi:i∈U)(ha:B≤F (c i)):
    2*M.R {i}=F (c i)+B:=by
  have E:=M.r_rec {i} (singleton_subset_iff.mpr hi)
  simp [top_singleton,r_empty M,max_eq_left muB,max_eq_right ha] at E
  linarith
theorem h_singleton (i:α)(hi:i∈U):
    2*M.H {i}=F (c i)+max (c i:ℝ) (F 0):=by
  have E:=M.h_rec {i} (singleton_subset_iff.mpr hi)
  simp [top_singleton,h_empty M] at E
  linarith

include hF

theorem active_H_gap (muB:F 0≤B)(S:Finset α)(hs:S⊆U)(hne:S.Nonempty)
    (active:∀ i∈S,B≤F (c i)):
    ((S.card:ℝ)+1)*(M.R S-M.H S)≤xAvg F B c S:=by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hcard:S.card=1
    · obtain ⟨i,rfl⟩:=card_eq_one.mp hcard
      have R:=r_singleton M muB i (hs (by simp)) (active i (by simp))
      have H:=h_singleton M i (hs (by simp))
      simp [xAvg,average_singleton,deficit]
      linarith only [R,H]
    · have h2:2≤S.card:=by have P:=card_pos.mpr hne;omega
      have sp:0<(S.card:ℝ):=by exact_mod_cast card_pos.mpr hne
      obtain ⟨j,hj⟩:=hne
      have actop:B≤F (top c S):=(active j hj).trans (hF.mono (le_top c hj))
      have HR:=M.r_rec S hs
      have HH:=M.h_rec S hs
      rw [max_eq_right actop] at HR
      have W:(∑ i∈S,(M.R (S.erase i)-max (c i:ℝ) (M.H (S.erase i))))≤xAvg F B c S:=by
        calc
          _≤∑ i∈S,xAvg F B c (S.erase i)/(S.card:ℝ):=by
            apply sum_le_sum
            intro i hi
            have he:(S.erase i).Nonempty:=card_pos.mp (by rw [card_erase_of_mem hi];omega)
            have I:=ih (S.erase i) (erase_ssubset hi) ((erase_subset i S).trans hs) he
              (fun k hk=>active k (mem_of_mem_erase hk))
            have E:((S.erase i).card:ℝ)+1=S.card:=by rw [card_erase_of_mem hi,Nat.cast_sub (by omega),Nat.cast_one];ring
            rw [E] at I
            apply (le_div_iff₀ sp).mpr
            have P:=mul_le_mul_of_nonneg_left (sub_le_sub_left (le_max_right (c i:ℝ) (M.H (S.erase i))) (M.R (S.erase i))) (Nat.cast_nonneg S.card : 0≤(S.card:ℝ))
            nlinarith only [I,P]
          _=xAvg F B c S:=by
            rw [←Finset.sum_div]
            unfold xAvg
            rw [sum_average_erase _ _ h2]
            field_simp <;> ring
      rw [Finset.sum_sub_distrib] at W
      nlinarith only [HR,HH,W]

theorem active_R_lower (S:Finset α)(hs:S⊆U)(hne:S.Nonempty)
    (active:∀ i∈S,B≤F (c i)):
    yAvg F B c S≤((S.card:ℝ)+1)*(M.R S-B):=by
  have eqn:=M.r_rec S hs
  have E: yAvg F B c S≤F (top c S)-B:=
    average_le _ _ hne _ (fun i hi=>sub_le_sub_right (hF.mono (le_top c hi)) B)
  have V:(S.card:ℝ)*B≤∑ i∈S,M.R (S.erase i):=by
    calc
      _=∑ i∈S,B:=by simp
      _≤_:=sum_le_sum fun i _=>r_ge M _ ((erase_subset i S).trans hs)
  have P:=le_max_right B (F (top c S))
  nlinarith only [eqn,E,V,P]

theorem active_full_R_lower (muB:F 0≤B)(S:Finset α)(hs:S⊆U)
    (active:∀ i∈S,B≤F (c i)):
    (S.card:ℝ)*yAvg F B c S ≤
      ((S.card:ℝ)+1)*((S.card:ℝ)+2)*(M.RB S-base F B):=by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h0:S=∅
    · subst S; rw [rb_empty M muB];simp
    · have hne:S.Nonempty:=nonempty_iff_ne_empty.mpr h0
      by_cases hcard:S.card=1
      · obtain ⟨i,rfl⟩:=card_eq_one.mp hcard
        have E:=M.rb_rec {i} (singleton_subset_iff.mpr (hs (by simp)))
        have R:=r_singleton M muB i (hs (by simp)) (active i (by simp))
        simp [rb_empty M muB] at E
        simp [yAvg,average_singleton,surplus]
        unfold base at *
        nlinarith only [E,R]
      · have h2:2≤S.card:=by have P:=card_pos.mpr hne;omega
        have rp:0<(S.card:ℝ)+1:=by positivity
        have sp:0<(S.card:ℝ):=by exact_mod_cast card_pos.mpr hne
        have ret:=M.rb_rec S hs
        have rl:=active_R_lower M hF S hs hne active
        have I:(∑ i∈S,(M.RB (S.erase i)-base F B))≥
            ((S.card:ℝ)-1)*yAvg F B c S/((S.card:ℝ)+1):=by
          calc
            _≥∑ i∈S,(((S.card:ℝ)-1)*yAvg F B c (S.erase i))/((S.card:ℝ)*((S.card:ℝ)+1)):=by
              apply sum_le_sum
              intro i hi
              have I:=ih (S.erase i) (erase_ssubset hi) ((erase_subset i S).trans hs)
                (fun j hj=>active j (mem_of_mem_erase hj))
              rw [card_erase_of_mem hi,Nat.cast_sub (by omega),Nat.cast_one] at I
              apply (div_le_iff₀ (mul_pos sp rp)).mpr
              nlinarith only [I]
            _=_:=by
              rw [←Finset.sum_div,←Finset.mul_sum]
              unfold yAvg
              rw [sum_average_erase _ _ h2]
              field_simp <;> ring
        rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul] at I
        have V:((S.card:ℝ)+1)*(∑ i∈S,M.RB (S.erase i)-(S.card:ℝ)*base F B)≥
            ((S.card:ℝ)-1)*yAvg F B c S:=by
          have Q:=(div_le_iff₀ rp).mp I
          nlinarith only [Q]
        have E:((S.card:ℝ)+2)*(M.RB S-base F B)=
          M.R S-B+(∑ i∈S,M.RB (S.erase i)-(S.card:ℝ)*base F B):=by
          rw [mul_sub,ret];unfold base;ring
        have T:=congrArg (fun x=>((S.card:ℝ)+1)*x) E
        nlinarith only [T,rl,V]

theorem active_full_gap (muB:F 0≤B)(bounds:∀ i∈U,(c i:ℝ)≤B)
    (S:Finset α)(hs:S⊆U)(hne:S.Nonempty)
    (active:∀ i∈S,B≤F (c i)):
    ((S.card:ℝ)+1)*((S.card:ℝ)+2)*(M.RB S-M.HB S)≤
      ((S.card:ℝ)-1)*xAvg F B c S+min (xAvg F B c S) (yAvg F B c S):=by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hcard:S.card=1
    · obtain ⟨i,rfl⟩:=card_eq_one.mp hcard
      have rb:=M.rb_rec {i} (singleton_subset_iff.mpr (hs (by simp)))
      have hb:=hb_rec_simple M hF bounds {i} (singleton_subset_iff.mpr (hs (by simp)))
      have rr:=r_singleton M muB i (hs (by simp)) (active i (by simp))
      have hh:=h_singleton M i (hs (by simp))
      simp [rb_empty M muB] at rb
      simp [hb_empty M muB] at hb
      simp [xAvg,yAvg,average_singleton,deficit,surplus]
      constructor
      · have P:=le_max_right B (M.H {i})
        nlinarith only [rb,hb,rr,hh,P]
      · have P:=le_max_left B (M.H {i})
        nlinarith only [rb,hb,rr,hh,P]
    · have h2:2≤S.card:=by have P:=card_pos.mpr hne;omega
      have rp:0<(S.card:ℝ)+1:=by positivity
      have sp:0<(S.card:ℝ):=by exact_mod_cast card_pos.mpr hne
      have rb:=M.rb_rec S hs
      have hb:=hb_rec_simple M hF bounds S hs
      have sR:=active_H_gap M hF muB S hs hne active
      have Sgap:((S.card:ℝ)+1)*(M.R S-max B (M.H S))≤xAvg F B c S:=by
        have P:=mul_le_mul_of_nonneg_left (sub_le_sub_left (le_max_right B (M.H S)) (M.R S)) rp.le
        nlinarith only [P,sR]
      have I: ∑ i∈S,(M.RB (S.erase i)-M.HB (S.erase i)) ≤
        (((S.card:ℝ)-2)*xAvg F B c S+min (xAvg F B c S) (yAvg F B c S))/((S.card:ℝ)+1):=by
        calc
          _≤∑ i∈S,((((S.card:ℝ)-2)*xAvg F B c (S.erase i)+
            min (xAvg F B c (S.erase i)) (yAvg F B c (S.erase i)))/((S.card:ℝ)*((S.card:ℝ)+1))):=by
            apply sum_le_sum
            intro i hi
            have he:(S.erase i).Nonempty:=card_pos.mp (by rw [card_erase_of_mem hi];omega)
            have I:=ih (S.erase i) (erase_ssubset hi) ((erase_subset i S).trans hs) he
              (fun j hj=>active j (mem_of_mem_erase hj))
            rw [card_erase_of_mem hi,Nat.cast_sub (by omega),Nat.cast_one] at I
            apply (le_div_iff₀ (mul_pos sp rp)).mpr
            nlinarith only [I]
          _≤_:=by
            rw [←Finset.sum_div,Finset.sum_add_distrib,←Finset.mul_sum]
            have A:(∑ i∈S,xAvg F B c (S.erase i))=(S.card:ℝ)*xAvg F B c S:=sum_average_erase _ _ h2
            have C:∑ i∈S,min (xAvg F B c (S.erase i)) (yAvg F B c (S.erase i))≤
                (S.card:ℝ)*min (xAvg F B c S) (yAvg F B c S):=sum_average_min_erase _ _ _ h2
            rw [A]
            apply (div_le_iff₀ (mul_pos sp rp)).mpr
            have E:((((S.card:ℝ)-2)*xAvg F B c S+
              min (xAvg F B c S) (yAvg F B c S))/((S.card:ℝ)+1))*((S.card:ℝ)*((S.card:ℝ)+1))=
              (S.card:ℝ)*(((S.card:ℝ)-2)*xAvg F B c S+min (xAvg F B c S) (yAvg F B c S)):=by
              field_simp <;> ring
            rw [E]
            linarith only [C]
      rw [Finset.sum_sub_distrib] at I
      have J:((S.card:ℝ)+1)*(∑ i∈S,M.RB (S.erase i)-∑ i∈S,M.HB (S.erase i))≤
          ((S.card:ℝ)-2)*xAvg F B c S+min (xAvg F B c S) (yAvg F B c S):=by
        have P:=(le_div_iff₀ rp).mp I
        nlinarith only [P]
      have E:((S.card:ℝ)+2)*(M.RB S-M.HB S)=
        M.R S-max B (M.H S)+(∑ i∈S,M.RB (S.erase i)-∑ i∈S,M.HB (S.erase i)):=by
        rw [mul_sub,rb,hb];ring
      have T:=congrArg (fun x=>((S.card:ℝ)+1)*x) E
      nlinarith only [T,Sgap,J]

#print axioms active_H_gap
#print axioms active_full_R_lower
#print axioms active_full_gap
end
end HeterogeneousSure
end OrderValue
