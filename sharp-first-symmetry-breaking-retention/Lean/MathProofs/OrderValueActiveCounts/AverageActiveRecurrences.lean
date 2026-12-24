import MathProofs.OrderValueActiveCounts.SubsetAverages
import MathProofs.OrderValueActiveCounts.RankMaxSums
namespace OrderValue
namespace HeterogeneousSure
open Finset
noncomputable section
variable {α:Type*}[DecidableEq α] {F:ℝ→ℝ}{c:α→NNReal}{B:ℝ}{U:Finset α}

theorem averaged_D_step (M:Recurrences F c B U)(hF:StageShape F)
    (bounds:∀ i∈U,(c i:ℝ)≤B)(r:ℕ)(hr:r+1≤U.card):
    subsetAvg U (r+1) (subsetD M)=subsetAvg U (r+1) (subsetG M)+subsetAvg U r (subsetD M):=by
  apply subsetAvg_recurrence U r hr
  intro T ht
  obtain ⟨hs,hc⟩:=mem_powersetCard.mp ht
  have E:=subsetD_rec M hF bounds T hs (card_pos.mp (by omega))
  rwa [hc] at E

theorem averaged_E_step (M:Recurrences F c B U)(r:ℕ)(hr:r+1≤U.card):
    subsetAvg U (r+1) (subsetE M)=subsetAvg U (r+1) (subsetV M)+subsetAvg U r (subsetE M):=by
  apply subsetAvg_recurrence U r hr
  intro T ht
  obtain ⟨hs,hc⟩:=mem_powersetCard.mp ht
  have E:=subsetE_rec M T hs (card_pos.mp (by omega))
  rwa [hc] at E

theorem averaged_V_step (M:Recurrences F c B U)(hF:StageShape F)
    (active:∀ i∈U,B≤F (c i))(r:ℕ)(hr:r+1≤U.card):
    subsetAvg U (r+1) (subsetV M)=subsetAvg U (r+1) (fun T=>F (top c T)-B)+subsetAvg U r (subsetV M):=by
  apply subsetAvg_recurrence U r hr
  intro T ht
  obtain ⟨hs,hc⟩:=mem_powersetCard.mp ht
  have ne:T.Nonempty:=card_pos.mp (by omega)
  obtain ⟨i,hi⟩:=ne
  have act: B≤F (top c T):=(active i (hs hi)).trans (hF.mono (le_top c hi))
  have E:=subsetV_rec M T hs ⟨i,hi⟩ act
  rwa [hc] at E

theorem averaged_G_le_V (M:Recurrences F c B U)(r:ℕ):
    subsetAvg U r (subsetG M)≤subsetAvg U r (subsetV M):=by
  unfold subsetAvg
  exact div_le_div_of_nonneg_right (sum_le_sum (fun T _=>subsetG_le_V M T)) (Nat.cast_nonneg _)

theorem averaged_G_le_x (M:Recurrences F c B U)(hF:StageShape F)(muB:F 0≤B)
    (active:∀ i∈U,B≤F (c i))(r:ℕ)(rp:0<r)(hr:r≤U.card):
    subsetAvg U r (subsetG M)≤xAvg F B c U:=by
  have nr:0<(r:ℝ):=by exact_mod_cast rp
  have Upos:U.Nonempty:=card_pos.mp (by omega)
  have Z:subsetAvg U r (fun T=>∑ i∈T,deficit F B (c i))=(r:ℝ)*xAvg F B c U:=
    subsetAvg_sum U Upos r hr _
  have K:(∑ T∈U.powersetCard r,subsetG M T)≤∑ T∈U.powersetCard r,(∑ i∈T,deficit F B (c i))/(r:ℝ):=by
    apply sum_le_sum
    intro T ht
    obtain ⟨hs,hc⟩:=mem_powersetCard.mp ht
    have H:=subsetG_le_x M hF muB T hs (card_pos.mp (by omega)) (fun i hi=>active i (hs hi))
    unfold xAvg average at H
    rwa [hc] at H
  unfold subsetAvg at Z ⊢
  rw [←sum_div] at K
  have L:=div_le_div_of_nonneg_right K (show 0≤(U.card.choose r:ℝ) from Nat.cast_nonneg _)
  have C:((r:ℝ)*xAvg F B c U)/(r:ℝ)=xAvg F B c U:=by field_simp
  rw [div_right_comm,Z,C] at L
  exact L

theorem averaged_D_sum (M:Recurrences F c B U)(hF:StageShape F)(muB:F 0≤B)
    (bounds:∀ i∈U,(c i:ℝ)≤B)(r:ℕ)(hr:r≤U.card):
    subsetAvg U r (subsetD M)=∑ j∈range r,subsetAvg U (j+1) (subsetG M):=by
  induction r with
  | zero=>simp [subsetAvg_zero,subsetD_empty M muB]
  | succ r ih=>
    rw [averaged_D_step M hF bounds r hr,ih (by omega),sum_range_succ]
    ring

theorem averaged_E_sum (M:Recurrences F c B U)(muB:F 0≤B)(r:ℕ)(hr:r≤U.card):
    subsetAvg U r (subsetE M)=∑ j∈range r,subsetAvg U (j+1) (subsetV M):=by
  induction r with
  | zero=>simp [subsetAvg_zero,subsetE_empty M muB]
  | succ r ih=>
    rw [averaged_E_step M r hr,ih (by omega),sum_range_succ]
    ring

theorem averaged_V_sum (M:Recurrences F c B U)(hF:StageShape F)(muB:F 0≤B)
    (active:∀ i∈U,B≤F (c i))(r:ℕ)(hr:r≤U.card):
    subsetAvg U r (subsetV M)=∑ j∈range r,subsetAvg U (j+1) (fun T=>F (top c T)-B):=by
  induction r with
  | zero=>simp [subsetAvg_zero,subsetV_empty M muB]
  | succ r ih=>
    rw [averaged_V_step M hF active r hr,ih (by omega),sum_range_succ]
    ring

theorem averaged_rank_max {n:ℕ}(c:Fin n→NNReal)(sort:Antitone c)(F:ℝ→ℝ)(B:ℝ)(r:ℕ):
    subsetAvg (univ:Finset (Fin n)) (r+1) (fun T=>F (top c T)-B)=
    (∑ i:Fin n, ((n-1-i.val).choose r:ℝ)*surplus F B (c i))/(n.choose (r+1):ℝ):=by
  unfold subsetAvg
  rw [sum_rank_max c sort F B r,card_univ,Fintype.card_fin]

#print axioms averaged_D_sum
#print axioms averaged_E_sum
#print axioms averaged_V_sum
#print axioms averaged_G_le_x
#print axioms averaged_rank_max
end
end HeterogeneousSure
end OrderValue
