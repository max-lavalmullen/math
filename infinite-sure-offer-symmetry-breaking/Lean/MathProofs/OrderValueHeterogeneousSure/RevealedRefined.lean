import MathProofs.OrderValueHeterogeneousSure.Active
namespace OrderValue
namespace HeterogeneousSure
open Finset
noncomputable section
variable {α:Type*}[DecidableEq α] {F:ℝ→ℝ}{c:α→NNReal}{B:ℝ}{U:Finset α}
variable (M:Recurrences F c B U)(hF:StageShape F)
include hF

theorem active_R_lower_linear (S:Finset α)(hs:S⊆U)(hne:S.Nonempty)
    (active:∀ i∈S,B≤F (c i)):
    (S.card:ℝ)*yAvg F B c S≤((S.card:ℝ)+1)*(M.R S-B):=by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hcard:S.card=1
    · simpa [hcard] using active_R_lower M hF S hs hne active
    · have h2:2≤S.card:=by have P:=card_pos.mpr hne;omega
      have sp:0<(S.card:ℝ):=by exact_mod_cast card_pos.mpr hne
      have E:yAvg F B c S≤F (top c S)-B:=
        average_le _ _ hne _ (fun i hi=>sub_le_sub_right (hF.mono (le_top c hi)) B)
      have eqn:=M.r_rec S hs
      have W:(∑ i∈S,(M.R (S.erase i)-B))≥((S.card:ℝ)-1)*yAvg F B c S:=by
        calc
          _≥∑ i∈S,(((S.card:ℝ)-1)*yAvg F B c (S.erase i))/(S.card:ℝ):=by
            apply sum_le_sum
            intro i hi
            have he:(S.erase i).Nonempty:=card_pos.mp (by rw [card_erase_of_mem hi];omega)
            have I:=ih _ (erase_ssubset hi) ((erase_subset i S).trans hs) he (fun j hj=>active j (mem_of_mem_erase hj))
            rw [card_erase_of_mem hi,Nat.cast_sub (by omega),Nat.cast_one] at I
            apply (div_le_iff₀ sp).mpr
            nlinarith only [I]
          _=_:=by
            rw [←sum_div,←mul_sum]
            unfold yAvg
            rw [sum_average_erase _ _ h2]
            field_simp <;> ring
      rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at W
      have Q:=le_max_right B (F (top c S))
      nlinarith only [E,eqn,W,Q]

theorem active_full_R_lower_quadratic (muB:F 0≤B)(S:Finset α)(hs:S⊆U)
    (active:∀ i∈S,B≤F (c i)):
    ((S.card:ℝ)*((S.card:ℝ)+1)/2)*yAvg F B c S ≤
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
        have rl:=active_R_lower_linear M hF S hs hne active
        have I:(∑ i∈S,(M.RB (S.erase i)-base F B))≥
            (((S.card:ℝ)-1)*(S.card:ℝ)/2)*yAvg F B c S/((S.card:ℝ)+1):=by
          calc
            _≥∑ i∈S,((((S.card:ℝ)-1)*(S.card:ℝ)/2)*yAvg F B c (S.erase i))/((S.card:ℝ)*((S.card:ℝ)+1)):=by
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
            (((S.card:ℝ)-1)*(S.card:ℝ)/2)*yAvg F B c S:=by
          have Q:=(div_le_iff₀ rp).mp I
          nlinarith only [Q]
        have E:((S.card:ℝ)+2)*(M.RB S-base F B)=
          M.R S-B+(∑ i∈S,M.RB (S.erase i)-(S.card:ℝ)*base F B):=by
          rw [mul_sub,ret];unfold base;ring
        have T:=congrArg (fun x=>((S.card:ℝ)+1)*x) E
        nlinarith only [T,rl,V]


#print axioms active_R_lower_linear
#print axioms active_full_R_lower_quadratic
end
end HeterogeneousSure
end OrderValue
