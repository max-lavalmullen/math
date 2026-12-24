import MathProofs.OrderValueActiveCounts.ActiveSubset
namespace OrderValue
namespace HeterogeneousSure
open Finset
noncomputable section
variable {α:Type*}[DecidableEq α] {F:ℝ→ℝ}{c:α→NNReal}{B A d:ℝ}{U:Finset α}

/-- If even the smallest singleton continuation dominates every lower sure
offer, none of the lower-offer stopping clamps binds on a nonempty suffix. -/
theorem hidden_nonempty_ge_cap (M:Recurrences F c B U)(hF:StageShape F)
    (act:∀ i∈U,B≤F (c i))(lo:∀ i∈U,d≤(c i:ℝ))
    (hBA:A≤B)(hAd:2*A≤B+d)
    (S:Finset α)(hs:S⊆U)(ne:S.Nonempty):A≤M.H S:=by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases card1:S.card=1
    · obtain ⟨i,rfl⟩:=card_eq_one.mp card1
      have hi:=hs (mem_singleton_self i)
      have E:=h_singleton M i hi
      linarith only [E,act i hi,lo i hi,hAd,le_max_left (c i:ℝ) (F 0)]
    · have h2:2≤S.card:=by have P:=card_pos.mpr ne;omega
      obtain ⟨j,hj⟩:=ne
      have E:=M.h_rec S hs
      have fB:B≤F (top c S):=(act j (hs hj)).trans (hF.mono (le_top c hj))
      have L:(S.card:ℝ)*A≤∑ i∈S,max (c i:ℝ) (M.H (S.erase i)):=by
        calc
          _=∑ i∈S,A:=by simp
          _≤_:=by
            apply sum_le_sum
            intro i hi
            have he:(S.erase i).Nonempty:=card_pos.mp (by rw [card_erase_of_mem hi];omega)
            exact (ih (S.erase i) (erase_ssubset hi) ((erase_subset i S).trans hs) he).trans (le_max_right _ _)
      have Z:0<(S.card:ℝ)+1:=by positivity
      have K:((S.card:ℝ)+1)*A≤((S.card:ℝ)+1)*M.H S:=by linarith only [E,fB,hBA,L]
      exact (mul_le_mul_left Z).mp K

/-- Exact active-set gap when nonempty hidden suffixes dominate lower offers. -/
theorem active_H_gap_eq (M:Recurrences F c B U)(hF:StageShape F)(muB:F 0≤B)
    (active:∀ i∈U,B≤F (c i))
    (dom:∀ T⊆U,T.Nonempty→∀ i∈U,(c i:ℝ)≤M.H T)
    (S:Finset α)(hs:S⊆U)(hne:S.Nonempty):
    ((S.card:ℝ)+1)*(M.R S-M.H S)=xAvg F B c S:=by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hcard:S.card=1
    · obtain ⟨i,rfl⟩:=card_eq_one.mp hcard
      have R:=r_singleton M muB i (hs (by simp)) (active i (hs (by simp)))
      have H:=h_singleton M i (hs (by simp))
      simp [xAvg,average_singleton,deficit]
      linarith only [R,H]
    · have h2:2≤S.card:=by have P:=card_pos.mpr hne;omega
      have sp:0<(S.card:ℝ):=by exact_mod_cast card_pos.mpr hne
      obtain ⟨j,hj⟩:=hne
      have actop:B≤F (top c S):=(active j (hs hj)).trans (hF.mono (le_top c hj))
      have HR:=M.r_rec S hs
      have HH:=M.h_rec S hs
      rw [max_eq_right actop] at HR
      have W:(∑ i∈S,(M.R (S.erase i)-max (c i:ℝ) (M.H (S.erase i))))=xAvg F B c S:=by
        calc
          _=∑ i∈S,xAvg F B c (S.erase i)/(S.card:ℝ):=by
            apply sum_congr rfl
            intro i hi
            have he:(S.erase i).Nonempty:=card_pos.mp (by rw [card_erase_of_mem hi];omega)
            have I:=ih (S.erase i) (erase_ssubset hi) ((erase_subset i S).trans hs) he
            have E:((S.erase i).card:ℝ)+1=S.card:=by rw [card_erase_of_mem hi,Nat.cast_sub (by omega),Nat.cast_one];ring
            rw [E] at I
            rw [max_eq_right (dom _ ((erase_subset i S).trans hs) he i (hs hi))]
            apply (eq_div_iff sp.ne').mpr
            linarith only [I]
          _=xAvg F B c S:=by
            rw [←Finset.sum_div]
            unfold xAvg
            rw [sum_average_erase _ _ h2]
            field_simp <;> ring
      rw [Finset.sum_sub_distrib] at W
      nlinarith only [HR,HH,W]

theorem subsetG_eq_min (M:Recurrences F c B U)(hF:StageShape F)(muB:F 0≤B)
    (act:∀ i∈U,B≤F (c i))
    (dom:∀ T⊆U,T.Nonempty→∀ i∈U,(c i:ℝ)≤M.H T)
    (S:Finset α)(hs:S⊆U)(hne:S.Nonempty):
    subsetG M S=min (subsetV M S) (xAvg F B c S):=by
  rw [←active_H_gap_eq M hF muB act dom S hs hne]
  unfold subsetG subsetV
  rw [←mul_min_of_nonneg _ _ (by positivity:0≤(S.card:ℝ)+1)]
  congr 1
  cases le_total B (M.H S) with
  | inl h => rw [max_eq_right h,min_eq_right (by linarith)]
  | inr h => rw [max_eq_left h,min_eq_left (by linarith)]
#print axioms hidden_nonempty_ge_cap
#print axioms active_H_gap_eq
#print axioms subsetG_eq_min
end
end HeterogeneousSure
end OrderValue
