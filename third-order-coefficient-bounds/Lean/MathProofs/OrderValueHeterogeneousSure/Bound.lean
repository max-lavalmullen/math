import MathProofs.OrderValueHeterogeneousSure.Active
namespace OrderValue
namespace HeterogeneousSure
open Finset
noncomputable section
variable {α:Type*} [DecidableEq α]
variable {F:ℝ→ℝ}{c:α→NNReal}{B:ℝ}{U:Finset α}

theorem active_average_bounds (hF:StageShape F) (muB:F 0≤B)
    (bounds:∀ i∈U,(c i:ℝ)≤B)(S:Finset α)(hs:S⊆U)(hne:S.Nonempty)
    (active:∀ i∈S,B≤F (c i)):
    0≤xAvg F B c S ∧ 0≤yAvg F B c S ∧
    2*xAvg F B c S+yAvg F B c S≤B ∧
    3*xAvg F B c S+2*yAvg F B c S≤F B:=by
  have P (i:α)(hi:i∈S):=active_pair_bounds hF (NNReal.coe_nonneg (c i)) (bounds i (hs hi)) muB (active i hi)
  have x0:0≤xAvg F B c S:=average_nonneg _ _ fun i hi=>(P i hi).1
  have y0:0≤yAvg F B c S:=average_nonneg _ _ fun i hi=>(P i hi).2.1
  have A:=average_le (fun i=>2*deficit F B (c i)+surplus F B (c i)) S hne B (fun i hi=>(P i hi).2.2.1)
  have C:=average_le (fun i=>3*deficit F B (c i)+2*surplus F B (c i)) S hne (F B) (fun i hi=>(P i hi).2.2.2)
  unfold average at A C
  rw [Finset.sum_add_distrib,←Finset.mul_sum,add_div,mul_div_assoc] at A
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,add_div,mul_div_assoc,mul_div_assoc] at C
  exact ⟨x0,y0,A,C⟩

theorem active_full_bound (M:Recurrences F c B U)(hF:StageShape F)(muB:F 0≤B)
    (bounds:∀ i∈U,(c i:ℝ)≤B)(B0:0≤B)(S:Finset α)(hs:S⊆U)
    (active:∀ i∈S,B≤F (c i)):
    24*M.RB S≤25*M.HB S:=by
  by_cases h0:S=∅
  · subst S;rw [rb_empty M muB,hb_empty M muB]
    unfold base
    linarith only [B0,hF.lower B]
  · have hne:S.Nonempty:=nonempty_iff_ne_empty.mpr h0
    have H:=active_full_gap M hF muB bounds S hs hne active
    have R:=active_full_R_lower M hF muB S hs active
    obtain ⟨xn,yn,L,K⟩:=active_average_bounds hF muB bounds S hs hne active
    have A:=uniform_loss_arithmetic S.card (card_pos.mpr hne) _ _ xn yn
    have bs:(5/2:ℝ)*xAvg F B c S+(3/2:ℝ)*yAvg F B c S≤base F B:=by
      unfold base
      linarith only [L,K]
    let N:ℝ:=((S.card:ℝ)+1)*((S.card:ℝ)+2)
    have Np:0<N:=by dsimp [N];positivity
    have P:=mul_le_mul_of_nonneg_left bs Np.le
    change 25*(((S.card:ℝ)-1)*xAvg F B c S+min (xAvg F B c S) (yAvg F B c S))≤
      N*((5/2:ℝ)*xAvg F B c S+(3/2:ℝ)*yAvg F B c S)+(S.card:ℝ)*yAvg F B c S at A
    change (S.card:ℝ)*yAvg F B c S≤N*(M.RB S-base F B) at R
    change N*(M.RB S-M.HB S)≤_ at H
    by_contra! contra
    have Q:=mul_lt_mul_of_pos_left contra Np
    nlinarith only [H,R,A,P,Q]

#print axioms active_full_bound
end
end HeterogeneousSure
end OrderValue
