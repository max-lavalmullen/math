import MathProofs.OrderValueStrongAverage.Cert25
import MathProofs.OrderValueHeterogeneousSure.RepeatedActual
namespace OrderValue
namespace HeterogeneousSure
open Finset MeasureTheory
noncomputable section
set_option maxHeartbeats 0
variable {α:Type*}[DecidableEq α] {F:ℝ→ℝ}{c:α→NNReal}{B:ℝ}{U:Finset α}

theorem active_25_exact_bound (M:Recurrences F c B U)(hF:StageShape F)(muB:F 0≤B)
    (bounds:∀ i∈U,(c i:ℝ)≤B)(S:Finset α)(hs:S⊆U)(card:S.card=25)
    (active:∀ i∈S,B≤F (c i)):
    11773*M.RB S≤11908*M.HB S:=by
  obtain ⟨v,hv,sort⟩:=descending_enumeration c 25 S card
  have vu:(univ:Finset (Fin 25)).map v⊆U:=by rw [hv]; exact hs
  let Q:=restrictRecurrences M v vu
  have vb:∀ i∈(univ:Finset (Fin 25)),((c∘v) i:ℝ)≤B:=by
    intro i hi
    apply bounds (v i);apply hs
    rw [←hv];exact mem_map.mpr ⟨i,hi,rfl⟩
  have va:∀ i:Fin 25, B≤F ((c∘v) i):=by
    intro i;apply active (v i);rw [←hv];exact mem_map.mpr ⟨i,mem_univ _,rfl⟩
  have H:=StrongAverage.strong_active_25_sorted Q hF muB vb va sort
  change 11773*M.RB (univ.map v)≤11908*M.HB (univ.map v) at H
  rwa [hv] at H

theorem active_25_pruned_bound (M:Recurrences F c B U)(hF:StageShape F)
    (B0:0≤B)(bounds:∀ i∈U,(c i:ℝ)≤B)(S:Finset α)(hs:S⊆U)
    (card:(activeSet F B c S).card=25):
    11773*M.RB S≤11908*M.HB S:=by
  rcases le_or_gt B (F 0) with h|h
  · have E:=high_mean_full_eq M hF h bounds S hs
    have H:=B0.trans (hb_ge M hF S hs)
    linarith only [E,H]
  · have R:=rb_eq_prune M hF S hs
    have H:=hb_ge_prune M hF bounds S hs
    have A:=active_25_exact_bound M hF h.le bounds (activeSet F B c S) ((active_subset S).trans hs) card
      (fun i hi=>(active_mem S i).mp hi |>.2)
    linarith only [R,H,A]

theorem actual_integrable_25_active {Ω:Type*}[MeasurableSpace Ω]
    (P:Measure Ω)[IsProbabilityMeasure P](X:Ω→ℝ)(hx:Measurable X)
    (ix:Integrable X P)(px:∀ᵐ w ∂P,0≤X w)
    {n:ℕ}(c:Fin n→NNReal)(x b:Fin n)(bx:b≠x)
    (bounds:∀ i,i≠x→(c i:ℝ)≤(c b:ℝ)):
    let F:=integralStage P X
    let B:ℝ:=c b
    let U:=((Finset.univ:Finset (Fin n)).erase x).erase b
    let G:=oneRandomStages F c x
    (activeSet F B c U).card=25 → 11773*revealedOrder G≤11908*hiddenOrder G:=by
  dsimp only
  intro card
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
  have H:=active_25_pruned_bound Q shape (NNReal.coe_nonneg _) ub U Subset.rfl card
  change 11773*revTest G id (insert b (insert x U))≤11908*hidSet G (insert b (insert x U)) at H
  have E:insert b (insert x U)=(Finset.univ:Finset (Fin n)):=by
    ext i; simp [U];tauto
  rw [E] at H
  change 11773*revealedOrder G≤11908*hiddenOrder G
  simpa [revTest,hidSet,revealedOrder,hiddenOrder] using H

#print axioms active_25_exact_bound
#print axioms active_25_pruned_bound
#print axioms actual_integrable_25_active


theorem active_25_sharpness (ε:ℝ)(he:0<ε):
    ∃ (X:Law 2)(B:NNReal),
      let x:Fin 27:=0
      let b:Fin 27:=1
      let c:=repeatedSure b B
      let G:=oneRandomStages (stop X) c x
      0<revealedOrder G ∧
      (activeSet (stop X) B c (((univ:Finset (Fin 27)).erase x).erase b)).card=25 ∧
      hiddenOrder G/revealedOrder G<11773/11908+ε:=by
  obtain ⟨X,B,R,A,H⟩:=actual_repeated_near 25 6 ε he
  have L:loss 25 6=135/11908:=by rw [loss_closed _ _ (by norm_num)];norm_num
  rw [L] at H
  refine ⟨X,B,R,A,?_⟩
  convert H using 1 <;> ring

#print axioms active_25_exact_bound
#print axioms active_25_pruned_bound
#print axioms actual_integrable_25_active
#print axioms active_25_sharpness
end
end HeterogeneousSure
end OrderValue
