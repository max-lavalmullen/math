import MathProofs.OrderValueHeterogeneousSure.Main
import MathProofs.OrderValueHeterogeneousSure.RevealedRefined
namespace OrderValue
namespace HeterogeneousSure
open Finset MeasureTheory
noncomputable section
variable {α:Type*}[DecidableEq α] {F:ℝ→ℝ}{c:α→NNReal}{B:ℝ}{U:Finset α}
theorem two_active_exact_bound (M:Recurrences F c B U)(hF:StageShape F)(muB:F 0≤B)
    (bounds:∀ i∈U,(c i:ℝ)≤B)(S:Finset α)(hs:S⊆U)(two:S.card=2)
    (active:∀ i∈S,B≤F (c i)):
    49*M.RB S≤51*M.HB S:=by
  have hne:S.Nonempty:=card_pos.mp (by omega)
  obtain ⟨xn,yn,L,K⟩:=active_average_bounds hF muB bounds S hs hne active
  have H:=active_full_gap M hF muB bounds S hs hne active
  have R:=active_full_R_lower_quadratic M hF muB S hs active
  rw [two] at H R
  norm_num at H R
  have bs:(5/2:ℝ)*xAvg F B c S+(3/2:ℝ)*yAvg F B c S≤base F B:=by
    unfold base;linarith only [L,K]
  have A:=min_le_left (xAvg F B c S) (yAvg F B c S)
  have D:=min_le_right (xAvg F B c S) (yAvg F B c S)
  linarith only [H,R,bs,A,D]

theorem two_active_pruned_bound (M:Recurrences F c B U)(hF:StageShape F)
    (B0:0≤B)(bounds:∀ i∈U,(c i:ℝ)≤B)(S:Finset α)(hs:S⊆U)
    (two:(activeSet F B c S).card=2):
    49*M.RB S≤51*M.HB S:=by
  rcases le_or_gt B (F 0) with h|h
  · have E:=high_mean_full_eq M hF h bounds S hs
    have H:=B0.trans (hb_ge M hF S hs)
    linarith only [E,H]
  · have R:=rb_eq_prune M hF S hs
    have H:=hb_ge_prune M hF bounds S hs
    have A:=two_active_exact_bound M hF h.le bounds (activeSet F B c S) ((active_subset S).trans hs) two
      (fun i hi=>(active_mem S i).mp hi |>.2)
    linarith only [R,H,A]

theorem actual_integrable_two_active {Ω:Type*}[MeasurableSpace Ω]
    (P:Measure Ω)[IsProbabilityMeasure P](X:Ω→ℝ)(hx:Measurable X)
    (ix:Integrable X P)(px:∀ᵐ w ∂P,0≤X w)
    {n:ℕ}(c:Fin n→NNReal)(x b:Fin n)(bx:b≠x)
    (bounds:∀ i,i≠x→(c i:ℝ)≤(c b:ℝ)):
    let F:=integralStage P X
    let B:ℝ:=c b
    let U:=((Finset.univ:Finset (Fin n)).erase x).erase b
    let G:=oneRandomStages F c x
    (activeSet F B c U).card=2 → 49*revealedOrder G≤51*hiddenOrder G:=by
  dsimp only
  intro two
  let F:=integralStage P X
  let U:=((Finset.univ:Finset (Fin n)).erase x).erase b
  let G:=oneRandomStages F c x
  have shape:=integrable_stage_shape P X hx ix px
  have xu:x∉U:=by simp [U]
  have bu:b∉U:=by simp [U]
  have ub:∀ i∈U,(c i:ℝ)≤(c b:ℝ):=by
    intro i hi
    exact bounds i (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
  let Q:=actualRecurrences F shape c x b bx U xu bu ub
  have H:=two_active_pruned_bound Q shape (NNReal.coe_nonneg _) ub U Subset.rfl two
  change 49*revTest G id (insert b (insert x U))≤51*hidSet G (insert b (insert x U)) at H
  have E:insert b (insert x U)=(Finset.univ:Finset (Fin n)):=by
    ext i;simp [U];tauto
  rw [E] at H
  change 49*revealedOrder G≤51*hiddenOrder G
  simpa [revTest,hidSet,revealedOrder,hiddenOrder] using H


#print axioms actual_integrable_two_active
#print axioms two_active_pruned_bound
#print axioms two_active_exact_bound
end
end HeterogeneousSure
end OrderValue
