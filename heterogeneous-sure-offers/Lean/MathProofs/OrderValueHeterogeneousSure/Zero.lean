import MathProofs.OrderValueHeterogeneousSure.Main
namespace OrderValue
namespace HeterogeneousSure
open Finset
noncomputable section
variable {α:Type*} [DecidableEq α]
variable {F:ℝ→ℝ}{c:α→NNReal}{B:ℝ}{U:Finset α}

theorem top_eq_pruned_zeros (S:Finset α)(zero:∀ i∈S,i∉activeSet F B c S→c i=0):
    top c S=top c (activeSet F B c S):=by
  apply le_antisymm _ (top_mono c (active_subset S))
  apply top_le c (top_nonneg c _)
  intro i hi
  by_cases h:i∈activeSet F B c S
  · exact le_top c h
  · rw [zero i hi h]
    exact top_nonneg c _

theorem h_eq_pruned_zeros (M:Recurrences F c B U)(hF:StageShape F)
    (S:Finset α)(hs:S⊆U)(zero:∀ i∈S,i∉activeSet F B c S→c i=0):
    M.H S=M.H (activeSet F B c S):=by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    let P:=activeSet F B c S
    have ps:P⊆S:=active_subset S
    have a:=M.h_rec S hs
    have b:=M.h_rec P (ps.trans hs)
    have E:=top_eq_pruned_zeros S zero
    have lower (i:α)(hi:i∈S):0≤M.H (S.erase i):=
      hF.mean_nonneg.trans (hidden_mean_lower M hF _ ((erase_subset i S).trans hs))
    have Z (i:α):∀ j∈S.erase i,j∉activeSet F B c (S.erase i)→c j=0:=by
      intro j hj hn
      apply zero j (mem_of_mem_erase hj)
      intro h
      rw [active_erase] at hn
      exact hn (mem_erase.mpr ⟨(mem_erase.mp hj).1,h⟩)
    have W:(∑ i∈P,max (c i:ℝ) (M.H (P.erase i)))+((S.card:ℝ)-P.card)*M.H P=
        ∑ i∈S,max (c i:ℝ) (M.H (S.erase i)):=by
      apply prune_sum_eq (F:=F) (B:=B) (c:=c)
      · intro i hi
        have I:=ih (S.erase i) (erase_ssubset (ps hi)) ((erase_subset i S).trans hs) (Z i)
        rw [active_erase] at I
        rw [I]
      · intro i hi hn
        have I:=ih (S.erase i) (erase_ssubset hi) ((erase_subset i S).trans hs) (Z i)
        rw [active_erase,erase_eq_of_notMem hn] at I
        rw [zero i hi hn,NNReal.coe_zero,max_eq_right (lower i hi),I]
    change top c S=top c P at E
    rw [E] at a
    apply mul_left_cancel₀ (show ((S.card:ℝ)+1)≠0 by positivity)
    nlinarith only [a,b,W]

theorem hb_eq_pruned_zeros (M:Recurrences F c B U)(hF:StageShape F)(B0:0≤B)
    (bounds:∀ i∈U,(c i:ℝ)≤B)
    (S:Finset α)(hs:S⊆U)(zero:∀ i∈S,i∉activeSet F B c S→c i=0):
    M.HB S=M.HB (activeSet F B c S):=by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    let P:=activeSet F B c S
    have ps:P⊆S:=active_subset S
    have a:=hb_rec_simple M hF bounds S hs
    have b:=hb_rec_simple M hF bounds P (ps.trans hs)
    have E:=h_eq_pruned_zeros M hF S hs zero
    have Z (i:α):∀ j∈S.erase i,j∉activeSet F B c (S.erase i)→c j=0:=by
      intro j hj hn
      apply zero j (mem_of_mem_erase hj)
      intro h
      rw [active_erase] at hn
      exact hn (mem_erase.mpr ⟨(mem_erase.mp hj).1,h⟩)
    have W:(∑ i∈P,M.HB (P.erase i))+((S.card:ℝ)-P.card)*M.HB P=
        ∑ i∈S,M.HB (S.erase i):=by
      apply prune_sum_eq (F:=F) (B:=B) (c:=c)
      · intro i hi
        have I:=ih (S.erase i) (erase_ssubset (ps hi)) ((erase_subset i S).trans hs) (Z i)
        rw [active_erase] at I
        exact I.symm
      · intro i hi hn
        have I:=ih (S.erase i) (erase_ssubset hi) ((erase_subset i S).trans hs) (Z i)
        rw [active_erase,erase_eq_of_notMem hn] at I
        exact I.symm
    change M.H S=M.H P at E
    rw [E] at a
    apply mul_left_cancel₀ (show ((S.card:ℝ)+2)≠0 by positivity)
    nlinarith only [a,b,W]

#print axioms hb_eq_pruned_zeros
end
end HeterogeneousSure
end OrderValue
