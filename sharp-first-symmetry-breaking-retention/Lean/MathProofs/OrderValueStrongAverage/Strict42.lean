import MathProofs.OrderValueStrongAverage.StrictCertificate
import MathProofs.OrderValueStrongAverage.Cert42
import MathProofs.OrderValueHeterogeneousSure.Strict
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset MeasureTheory
noncomputable section
set_option maxHeartbeats 0

theorem strong_active_42_strict {F:ℝ→ℝ}{c:Fin 42→NNReal}{B:ℝ}
    (M:Recurrences F c B univ)(hF:StageShape F)(muB:F 0<B)(strict:∀ t>0,F t<F 0+t)
    (bounds:∀ i∈(univ:Finset (Fin 42)),(c i:ℝ)≤B)
    (act:∀ i:Fin 42,B≤F (c i))(sorted:Antitone c):
    45406349082953*M.RB univ<45745262998392*M.HB univ:=by
  let row:ExtRow 42:=Sum.inl (.deficit 2)
  let w:ℚ:=1446397050158/1728745404009
  have H:=extended_sorted_strict (by decide : 0<42) (338913915439/45745262998392:ℚ) extCert42 extCert42_valid extCert42_eq M hF muB.le bounds act sorted (by
    refine ⟨(row,w),?_,?_,?_⟩
    · simp [extCert42,row,w]
    · norm_num [w]
    · change dot (rowCoeffFast (.deficit (2:Fin 42))) _<0
      rw [funext (rowCoeffFast_eq (.deficit (2:Fin 42))),row_eval]
      exact deficit_row_strict hF muB strict (NNReal.coe_nonneg (c 2)) (act 2))
  norm_num at H
  linarith only [H]

#print axioms strong_active_42_strict
end
end StrongAverage
open Finset MeasureTheory
noncomputable section
variable {α:Type*}[DecidableEq α] {F:ℝ→ℝ}{c:α→NNReal}{B:ℝ}{U:Finset α}

theorem active_42_exact_strict (M:Recurrences F c B U)(hF:StageShape F)(muB:F 0<B)(strict:∀ t>0,F t<F 0+t)
    (bounds:∀ i∈U,(c i:ℝ)≤B)(S:Finset α)(hs:S⊆U)(card:S.card=42)
    (active:∀ i∈S,B≤F (c i)):
    45406349082953*M.RB S<45745262998392*M.HB S:=by
  obtain ⟨v,hv,sort⟩:=descending_enumeration c 42 S card
  have vu:(univ:Finset (Fin 42)).map v⊆U:=by rw [hv]; exact hs
  let Q:=restrictRecurrences M v vu
  have vb:∀ i∈(univ:Finset (Fin 42)),((c∘v) i:ℝ)≤B:=by
    intro i hi
    apply bounds (v i);apply hs
    rw [←hv];exact mem_map.mpr ⟨i,hi,rfl⟩
  have va:∀ i:Fin 42, B≤F ((c∘v) i):=by
    intro i;apply active (v i);rw [←hv];exact mem_map.mpr ⟨i,mem_univ _,rfl⟩
  have H:=StrongAverage.strong_active_42_strict Q hF muB strict vb va sort
  change 45406349082953*M.RB (univ.map v)<45745262998392*M.HB (univ.map v) at H
  rwa [hv] at H

theorem active_42_pruned_strict (M:Recurrences F c B U)(hF:StageShape F)
    (strict:0<F 0→∀ t>0,F t<F 0+t)(B0:0≤B)(bounds:∀ i∈U,(c i:ℝ)≤B)
    (S:Finset α)(hs:S⊆U)(rpos:0<M.RB S)(card:(activeSet F B c S).card=42):
    45406349082953*M.RB S<45745262998392*M.HB S:=by
  rcases le_or_gt B (F 0) with h|h
  · have E:=high_mean_full_eq M hF h bounds S hs
    linarith only [E,rpos]
  · let P:=activeSet F B c S
    have ps:P⊆U:=(active_subset S).trans hs
    have R:=rb_eq_prune M hF S hs
    have H:=hb_ge_prune M hF bounds S hs
    change M.RB S=M.RB P at R
    change M.HB P≤M.HB S at H
    by_cases pe:P=∅
    · rw [pe,rb_empty M h.le] at R
      rw [pe,hb_empty M h.le] at H
      linarith only [R,H,rpos]
    · have hne:P.Nonempty:=nonempty_iff_ne_empty.mpr pe
      have act:∀ i∈P,B≤F (c i):=fun i hi=>(active_mem S i).mp hi |>.2
      by_cases mp:0<F 0
      · have T:=active_42_exact_strict M hF h (strict mp) bounds P ps card act
        linarith only [T,R,H]
      · have mz:F 0=0:=le_antisymm (le_of_not_gt mp) hF.mean_nonneg
        have E (i:α)(hi:i∈P):F (c i)=(c i:ℝ):=by
          apply le_antisymm _ (hF.lower _)
          have T:=hF.upper (c i) (NNReal.coe_nonneg _)
          rw [mz,zero_add] at T
          exact T
        have topE (i:α)(hi:i∈P):(c i:ℝ)=B:=by
          have a:=act i hi;rw [E i hi] at a
          exact le_antisymm (bounds i (ps hi)) a
        have X:xAvg F B c P=0:=by
          unfold xAvg average
          have Q:∑ i∈P,deficit F B (c i)=0:=by
            apply sum_eq_zero
            intro i hi
            unfold deficit
            rw [topE i hi,mz,max_eq_left B0,sub_self]
          rw [Q,zero_div]
        have Y:yAvg F B c P=0:=by
          unfold yAvg average
          have Q:∑ i∈P,surplus F B (c i)=0:=by
            apply sum_eq_zero
            intro i hi
            unfold surplus
            rw [E i hi,topE i hi,sub_self]
          rw [Q,zero_div]
        have G:=active_full_gap M hF h.le bounds P ps hne act
        rw [X,Y,min_self,mul_zero,zero_add] at G
        have p:0<((P.card:ℝ)+1)*((P.card:ℝ)+2):=by positivity
        have K:M.RB P-M.HB P≤0:=by
          by_contra! h
          have Q:=mul_pos p h
          linarith only [Q,G]
        linarith only [K,R,H,rpos]

theorem actual_integrable_42_strict {Ω:Type*}[MeasurableSpace Ω]
    (P:Measure Ω)[IsProbabilityMeasure P](X:Ω→ℝ)(hx:Measurable X)
    (ix:Integrable X P)(px:∀ᵐ w ∂P,0≤X w)
    {n:ℕ}(c:Fin n→NNReal)(x b:Fin n)(bx:b≠x)
    (bounds:∀ i,i≠x → (c i:ℝ)≤(c b:ℝ)):
    let F:=integralStage P X
    let B:ℝ:=c b
    let U:=((Finset.univ:Finset (Fin n)).erase x).erase b
    let G:=oneRandomStages F c x
    (activeSet F B c U).card=42 → 0<revealedOrder G → 45406349082953*revealedOrder G<45745262998392*hiddenOrder G:=by
  dsimp only
  intro card pos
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
  have E:insert b (insert x U)=(Finset.univ:Finset (Fin n)):=by
    ext i; simp [U];tauto
  have rp:0<Q.RB U:=by
    change 0<revTest G id (insert b (insert x U))
    rw [E]
    simpa [revTest,revealedOrder] using pos
  have H:=active_42_pruned_strict Q shape (integral_shape_strict P X hx ix px) (NNReal.coe_nonneg _) ub U Subset.rfl rp card
  change 45406349082953*revTest G id (insert b (insert x U))<45745262998392*hidSet G (insert b (insert x U)) at H
  rw [E] at H
  change 45406349082953*revealedOrder G<45745262998392*hiddenOrder G
  simpa [revTest,hidSet,revealedOrder,hiddenOrder] using H


#print axioms actual_integrable_42_strict
end
end HeterogeneousSure
end OrderValue
