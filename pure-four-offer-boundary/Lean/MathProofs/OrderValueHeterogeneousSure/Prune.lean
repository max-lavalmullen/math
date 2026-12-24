import MathProofs.OrderValueHeterogeneousSure.Bound
namespace OrderValue
namespace HeterogeneousSure
open Finset
noncomputable section
variable {α:Type*} [DecidableEq α]
variable {F:ℝ→ℝ}{c:α→NNReal}{B:ℝ}{U:Finset α}

def activeSet (F:ℝ→ℝ)(B:ℝ)(c:α→NNReal)(S:Finset α):Finset α:=by
  classical
  exact S.filter (fun i=>B≤F (c i))

theorem active_mem (S:Finset α)(i:α):i∈activeSet F B c S↔i∈S ∧ B≤F (c i):=by
  classical
  simp [activeSet]
theorem active_subset (S:Finset α):activeSet F B c S⊆S:=fun i hi=>(active_mem S i).mp hi |>.1
theorem active_erase (S:Finset α)(i:α):activeSet F B c (S.erase i)=(activeSet F B c S).erase i:=by
  ext j
  rw [active_mem,mem_erase,mem_erase,active_mem]
  tauto

theorem active_top (hF:StageShape F) (S:Finset α):
    max B (F (top c S))=max B (F (top c (activeSet F B c S))):=by
  classical
  by_cases hn:S.Nonempty
  · have E: S.sup c∈c '' (S:Set α):=Finset.sup_mem_of_nonempty (f:=c) hn
    obtain ⟨i,hi,he⟩:=E
    have V:top c S=(c i:ℝ):=by
      unfold top
      exact_mod_cast he.symm
    by_cases H:B≤F (top c S)
    · have hia:i∈activeSet F B c S:=(active_mem S i).mpr ⟨hi,V ▸ H⟩
      have W:top c (activeSet F B c S)=top c S:=by
        apply le_antisymm (top_mono c (active_subset S))
        rw [V]
        exact le_top c hia
      rw [W]
    · have T:F (top c (activeSet F B c S))≤B:=(hF.mono (top_mono c (active_subset S))).trans (le_of_not_ge H)
      rw [max_eq_left (le_of_not_ge H),max_eq_left T]
  · have E:S=∅:=not_nonempty_iff_eq_empty.mp hn
    simp [E,activeSet]

/-- Split a sum over active and inactive labels without treating equal
payoff values as indistinguishable labels. -/
theorem prune_sum_ge (S:Finset α)(f g:α→ℝ)(z:ℝ)
    (ha:∀ i∈activeSet F B c S,g i≤f i)
    (hn:∀ i∈S,i∉activeSet F B c S→z≤f i):
    (∑ i∈activeSet F B c S,g i)+((S.card:ℝ)-(activeSet F B c S).card)*z≤∑ i∈S,f i:=by
  classical
  let P:=activeSet F B c S
  have Psub:P⊆S:=active_subset S
  have cardE:(S\P).card=S.card-P.card:=card_sdiff Psub
  have E:(∑ i∈S\P,z)=((S.card:ℝ)-P.card)*z:=by
    simp only [sum_const,nsmul_eq_mul,cardE,Nat.cast_sub (card_le_card Psub)]
  change (∑ i∈P,g i)+((S.card:ℝ)-P.card)*z≤∑ i∈S,f i
  rw [←E,←Finset.sum_sdiff Psub]
  have A:∑ i∈P,g i≤∑ i∈P,f i:=sum_le_sum ha
  have C:∑ i∈S\P,z≤∑ i∈S\P,f i:=sum_le_sum fun i hi=>hn i (mem_sdiff.mp hi).1 (mem_sdiff.mp hi).2
  linarith only [A,C]

theorem prune_sum_eq (S:Finset α)(f g:α→ℝ)(z:ℝ)
    (ha:∀ i∈activeSet F B c S,g i=f i)
    (hn:∀ i∈S,i∉activeSet F B c S→z=f i):
    (∑ i∈activeSet F B c S,g i)+((S.card:ℝ)-(activeSet F B c S).card)*z=∑ i∈S,f i:=by
  apply le_antisymm
  · exact prune_sum_ge S f g z (fun i hi=>(ha i hi).le) (fun i hi hn'=>(hn i hi hn').le)
  · have I:=prune_sum_ge (F:=F) (B:=B) (c:=c) S (fun i=>-f i) (fun i=>-g i) (-z)
      (fun i hi=>by simp [ha i hi]) (fun i hi h=>by simp [hn i hi h])
    rw [Finset.sum_neg_distrib,Finset.sum_neg_distrib,mul_neg] at I
    linarith only [I]

theorem r_eq_prune (M:Recurrences F c B U)(hF:StageShape F)(S:Finset α)(hs:S⊆U):
    M.R S=M.R (activeSet F B c S):=by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    let P:=activeSet F B c S
    have ps:P⊆S:=active_subset S
    have a:=M.r_rec S hs
    have b:=M.r_rec P (ps.trans hs)
    have E:=active_top (F:=F) (B:=B) (c:=c) hF S
    have W:(∑ i∈P,M.R (P.erase i))+((S.card:ℝ)-P.card)*M.R P=∑ i∈S,M.R (S.erase i):=by
      apply prune_sum_eq (F:=F) (B:=B) (c:=c)
      · intro i hi
        have I:=ih (S.erase i) (erase_ssubset (ps hi)) ((erase_subset i S).trans hs)
        rw [active_erase] at I
        exact I.symm
      · intro i hi hn
        have I:=ih (S.erase i) (erase_ssubset hi) ((erase_subset i S).trans hs)
        rw [active_erase,erase_eq_of_notMem hn] at I
        exact I.symm
    have ep:0<(S.card:ℝ)+1:=by positivity
    change max B (F (top c S))=max B (F (top c P)) at E
    apply (mul_left_cancel₀ ep.ne' ?_)
    nlinarith only [a,b,E,W]

theorem h_ge_prune (M:Recurrences F c B U)(hF:StageShape F)(S:Finset α)(hs:S⊆U):
    M.H (activeSet F B c S)≤M.H S:=by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    let P:=activeSet F B c S
    have ps:P⊆S:=active_subset S
    have a:=M.h_rec S hs
    have b:=M.h_rec P (ps.trans hs)
    have W:(∑ i∈P,max (c i:ℝ) (M.H (P.erase i)))+((S.card:ℝ)-P.card)*M.H P≤
        ∑ i∈S,max (c i:ℝ) (M.H (S.erase i)):=by
      apply prune_sum_ge (F:=F) (B:=B) (c:=c)
      · intro i hi
        have I:=ih (S.erase i) (erase_ssubset (ps hi)) ((erase_subset i S).trans hs)
        rw [active_erase] at I
        exact max_le_max_left _ I
      · intro i hi hn
        have I:=ih (S.erase i) (erase_ssubset hi) ((erase_subset i S).trans hs)
        rw [active_erase,erase_eq_of_notMem hn] at I
        exact I.trans (le_max_right _ _)
    have E:=hF.mono (top_mono c ps)
    have ep:0<(S.card:ℝ)+1:=by positivity
    change M.H P≤M.H S
    by_contra! contra
    have Q:=mul_lt_mul_of_pos_left contra ep
    nlinarith only [a,b,E,W,Q]

theorem rb_eq_prune (M:Recurrences F c B U)(hF:StageShape F)(S:Finset α)(hs:S⊆U):
    M.RB S=M.RB (activeSet F B c S):=by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    let P:=activeSet F B c S
    have ps:P⊆S:=active_subset S
    have a:=M.rb_rec S hs
    have b:=M.rb_rec P (ps.trans hs)
    have E:=r_eq_prune M hF S hs
    have W:(∑ i∈P,M.RB (P.erase i))+((S.card:ℝ)-P.card)*M.RB P=∑ i∈S,M.RB (S.erase i):=by
      apply prune_sum_eq (F:=F) (B:=B) (c:=c)
      · intro i hi
        have I:=ih (S.erase i) (erase_ssubset (ps hi)) ((erase_subset i S).trans hs)
        rw [active_erase] at I
        exact I.symm
      · intro i hi hn
        have I:=ih (S.erase i) (erase_ssubset hi) ((erase_subset i S).trans hs)
        rw [active_erase,erase_eq_of_notMem hn] at I
        exact I.symm
    have ep:0<(S.card:ℝ)+2:=by positivity
    change M.R S=M.R P at E
    apply (mul_left_cancel₀ ep.ne' ?_)
    nlinarith only [a,b,E,W]

theorem hb_ge_prune (M:Recurrences F c B U)(hF:StageShape F)(bounds:∀ i∈U,(c i:ℝ)≤B)
    (S:Finset α)(hs:S⊆U):
    M.HB (activeSet F B c S)≤M.HB S:=by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    let P:=activeSet F B c S
    have ps:P⊆S:=active_subset S
    have a:=hb_rec_simple M hF bounds S hs
    have b:=hb_rec_simple M hF bounds P (ps.trans hs)
    have E:=max_le_max_left B (h_ge_prune M hF S hs)
    have W:(∑ i∈P,M.HB (P.erase i))+((S.card:ℝ)-P.card)*M.HB P≤∑ i∈S,M.HB (S.erase i):=by
      apply prune_sum_ge (F:=F) (B:=B) (c:=c)
      · intro i hi
        have I:=ih (S.erase i) (erase_ssubset (ps hi)) ((erase_subset i S).trans hs)
        rw [active_erase] at I
        exact I
      · intro i hi hn
        have I:=ih (S.erase i) (erase_ssubset hi) ((erase_subset i S).trans hs)
        rw [active_erase,erase_eq_of_notMem hn] at I
        exact I
    have ep:0<(S.card:ℝ)+2:=by positivity
    change M.HB P≤M.HB S
    by_contra! contra
    have Q:=mul_lt_mul_of_pos_left contra ep
    nlinarith only [a,b,E,W,Q]

/-- Inactive lower sure offers can be ignored without any loss of the
announced-order benchmark; the hidden optimum can only benefit from having
them. -/
theorem low_mean_full_bound (M:Recurrences F c B U)(hF:StageShape F)
    (B0:0≤B)(muB:F 0≤B)(bounds:∀ i∈U,(c i:ℝ)≤B)(S:Finset α)(hs:S⊆U):
    24*M.RB S≤25*M.HB S:=by
  have R:=rb_eq_prune M hF S hs
  have H:=hb_ge_prune M hF bounds S hs
  have A:=active_full_bound M hF muB bounds B0 (activeSet F B c S) ((active_subset S).trans hs)
    (fun i hi=>(active_mem S i).mp hi |>.2)
  linarith only [R,H,A]

theorem hidden_mean_lower (M:Recurrences F c B U)(hF:StageShape F)(S:Finset α)(hs:S⊆U):
    F 0≤M.H S:=by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have E:=M.h_rec S hs
    have top0:=hF.mono (top_nonneg c S)
    have W:(S.card:ℝ)*F 0≤∑ i∈S,max (c i:ℝ) (M.H (S.erase i)):=by
      calc
        _=∑ i∈S,F 0:=by simp
        _≤_:=sum_le_sum fun i hi=>(ih (S.erase i) (erase_ssubset hi) ((erase_subset i S).trans hs)).trans (le_max_right _ _)
    have p:0<(S.card:ℝ)+1:=by positivity
    by_contra! contra
    nlinarith only [E,top0,W,mul_lt_mul_of_pos_left contra p]

theorem high_mean_R_eq_H (M:Recurrences F c B U)(hF:StageShape F)(muB:B≤F 0)
    (bounds:∀ i∈U,(c i:ℝ)≤B)(S:Finset α)(hs:S⊆U):
    M.R S=M.H S:=by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have r:=M.r_rec S hs
    have h:=M.h_rec S hs
    rw [max_eq_right (muB.trans (hF.mono (top_nonneg c S)))] at r
    have E:∑ i∈S,M.R (S.erase i)=∑ i∈S,max (c i:ℝ) (M.H (S.erase i)):=by
      apply sum_congr rfl
      intro i hi
      have I:=ih (S.erase i) (erase_ssubset hi) ((erase_subset i S).trans hs)
      rw [I,max_eq_right ((bounds i (hs hi)).trans (muB.trans (hidden_mean_lower M hF _ ((erase_subset i S).trans hs))))]
    rw [E] at r
    exact mul_left_cancel₀ (show ((S.card:ℝ)+1)≠0 by positivity) (r.trans h.symm)

theorem high_mean_full_eq (M:Recurrences F c B U)(hF:StageShape F)(muB:B≤F 0)
    (bounds:∀ i∈U,(c i:ℝ)≤B)(S:Finset α)(hs:S⊆U):
    M.RB S=M.HB S:=by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have r:=M.rb_rec S hs
    have h:=hb_rec_simple M hF bounds S hs
    rw [high_mean_R_eq_H M hF muB bounds S hs] at r
    rw [max_eq_right (muB.trans (hidden_mean_lower M hF S hs))] at h
    have E:∑ i∈S,M.RB (S.erase i)=∑ i∈S,M.HB (S.erase i):=
      sum_congr rfl (fun i hi=>ih (S.erase i) (erase_ssubset hi) ((erase_subset i S).trans hs))
    rw [E] at r
    exact mul_left_cancel₀ (show ((S.card:ℝ)+2)≠0 by positivity) (r.trans h.symm)

theorem heterogeneous_full_bound (M:Recurrences F c B U)(hF:StageShape F)
    (B0:0≤B)(bounds:∀ i∈U,(c i:ℝ)≤B)(S:Finset α)(hs:S⊆U):
    24*M.RB S≤25*M.HB S:=by
  rcases le_total (F 0) B with h|h
  · exact low_mean_full_bound M hF B0 h bounds S hs
  · have E:=high_mean_full_eq M hF h bounds S hs
    have N:=B0.trans (hb_ge M hF S hs)
    linarith only [E,N]

#print axioms heterogeneous_full_bound
#print axioms rb_eq_prune
#print axioms hb_ge_prune
#print axioms low_mean_full_bound
end
end HeterogeneousSure
end OrderValue
