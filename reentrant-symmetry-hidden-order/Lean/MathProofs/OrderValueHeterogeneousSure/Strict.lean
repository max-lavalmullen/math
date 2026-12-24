import MathProofs.OrderValueHeterogeneousSure.Main
namespace OrderValue
namespace HeterogeneousSure
open Finset MeasureTheory
noncomputable section

/-- A positive-mean nonnegative finite law has strict stop-loss
upper bound at every positive strike. -/
theorem finite_strict_upper {k:ℕ}(X:Law k)(mp:0<mu X)(t:ℝ)(tp:0<t):
    stop X t<mu X+t:=by
  have E:∃ i:Fin k,0<X.p i*X.x i:=by
    by_contra! h
    have Q:=Finset.sum_nonpos (fun i (_:i∈(Finset.univ:Finset (Fin k)))=>h i)
    unfold mu at mp
    linarith only [Q,mp]
  obtain ⟨i,hi⟩:=E
  have pi:0<X.p i:=by
    by_contra! h
    have hz:=le_antisymm h (X.pp i)
    rw [hz,zero_mul] at hi
    linarith
  have xi:0<X.x i:=by
    by_contra! h
    have hz:=le_antisymm h (X.xp i)
    rw [hz,mul_zero] at hi
    linarith
  have W:stop X t<∑ j,X.p j*(X.x j+t):=by
    unfold stop
    exact Finset.sum_lt_sum (fun j _=>mul_le_mul_of_nonneg_left (max_le (by linarith only [tp]) (by linarith only [X.xp j])) (X.pp j))
      ⟨i,mem_univ _,mul_lt_mul_of_pos_left (max_lt (by linarith only [tp]) (by linarith only [xi])) pi⟩
  simp only [mul_add,sum_add_distrib,←sum_mul,X.mass,one_mul] at W
  exact W

theorem finite_shape_strict {k:ℕ}(X:Law k)(mp:0<stop X 0)(t:ℝ)(tp:0<t):
    stop X t<stop X 0+t:=by
  have E:stop X 0=mu X:=by
    unfold stop mu
    apply sum_congr rfl
    intro i hi;rw [max_eq_left (X.xp i)]
  rw [E] at mp ⊢
  exact finite_strict_upper X mp t tp

theorem integral_shape_strict {Ω:Type*}[MeasurableSpace Ω]
    (P:Measure Ω)[IsProbabilityMeasure P](X:Ω→ℝ)(hx:Measurable X)
    (ix:Integrable X P)(px:∀ᵐ w ∂P,0≤X w)(mp:0 < integralStage P X 0)
    (t:ℝ)(tp:0<t):integralStage P X t < integralStage P X 0+t:=by
  obtain ⟨L,M,H⟩:=integral_stage_exact_linear_panel_ae P X hx ix px (![t]:Fin 1→ℝ)
  have E:stop L t=integralStage P X t:=by simpa using H 0
  rw [←M,←E]
  exact finite_strict_upper L (by rw [M]; exact mp) t tp

variable {α:Type*}[DecidableEq α]
variable {F:ℝ→ℝ}{c:α→NNReal}{B:ℝ}{U:Finset α}

theorem active_pair_strict (hF:StageShape F)(mp:0<F 0)
    (strict:∀ t>0,F t<F 0+t) (muB:F 0<B) {z:ℝ}(z0:0≤z)(active:B≤F z):
    2*deficit F B z+surplus F B z<B:=by
  have zp:0<z:=by
    by_contra! h
    have E:z=0:=le_antisymm h z0
    rw [E] at active
    linarith
  have E:=strict z zp
  unfold deficit surplus
  linarith only [E,le_max_left z (F 0),le_max_right z (F 0)]

theorem active_base_strict (hF:StageShape F)(mp:0<F 0)(strict:∀ t>0,F t<F 0+t)
    (muB:F 0<B)(bounds:∀ i∈U,(c i:ℝ)≤B)(S:Finset α)(hs:S⊆U)(hne:S.Nonempty)
    (active:∀ i∈S,B≤F (c i)):
    (5/2:ℝ)*xAvg F B c S+(3/2:ℝ)*yAvg F B c S<base F B:=by
  obtain ⟨_,_,_,K⟩:=active_average_bounds hF muB.le bounds S hs hne active
  have A:∑ i∈S,(2*deficit F B (c i)+surplus F B (c i))<∑ i∈S,B:=by
    obtain ⟨i,hi⟩:=hne
    exact sum_lt_sum (fun j hj=>(active_pair_strict hF mp strict muB (NNReal.coe_nonneg _) (active j hj)).le)
      ⟨i,hi,active_pair_strict hF mp strict muB (NNReal.coe_nonneg _) (active i hi)⟩
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,nsmul_eq_mul] at A
  have P:0<(S.card:ℝ):=by exact_mod_cast card_pos.mpr hne
  have L:2*xAvg F B c S+yAvg F B c S<B:=by
    unfold xAvg yAvg average
    rw [←mul_div_assoc,←add_div]
    exact (div_lt_iff₀ P).mpr (by simpa [mul_comm] using A)
  unfold base
  linarith only [L,K]

theorem active_full_strict (M:Recurrences F c B U)(hF:StageShape F)(mp:0<F 0)
    (strict:∀ t>0,F t<F 0+t)(muB:F 0<B)(bounds:∀ i∈U,(c i:ℝ)≤B)
    (S:Finset α)(hs:S⊆U)(hne:S.Nonempty)(active:∀ i∈S,B≤F (c i)):
    24*M.RB S<25*M.HB S:=by
  have H:=active_full_gap M hF muB.le bounds S hs hne active
  have R:=active_full_R_lower M hF muB.le S hs active
  obtain ⟨xn,yn,_,_⟩:=active_average_bounds hF muB.le bounds S hs hne active
  have A:=uniform_loss_arithmetic S.card (card_pos.mpr hne) _ _ xn yn
  have bs:=active_base_strict hF mp strict muB bounds S hs hne active
  let N:ℝ:=((S.card:ℝ)+1)*((S.card:ℝ)+2)
  have Np:0<N:=by dsimp [N];positivity
  have P:=mul_lt_mul_of_pos_left bs Np
  change 25*(((S.card:ℝ)-1)*xAvg F B c S+min (xAvg F B c S) (yAvg F B c S))≤
      N*((5/2:ℝ)*xAvg F B c S+(3/2:ℝ)*yAvg F B c S)+(S.card:ℝ)*yAvg F B c S at A
  change (S.card:ℝ)*yAvg F B c S≤N*(M.RB S-base F B) at R
  change N*(M.RB S-M.HB S)≤_ at H
  by_contra! contra
  have Q:=mul_le_mul_of_nonneg_left contra Np.le
  nlinarith only [H,R,A,P,Q]

theorem full_strict (M:Recurrences F c B U)(hF:StageShape F)
    (strict:0<F 0→∀ t>0,F t<F 0+t)(B0:0≤B)(bounds:∀ i∈U,(c i:ℝ)≤B)
    (S:Finset α)(hs:S⊆U)(rpos:0<M.RB S):
    24*M.RB S<25*M.HB S:=by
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
      · have T:=active_full_strict M hF mp (strict mp) h bounds P ps hne act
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

theorem heterogeneous_one_random_integrable_strict {Ω:Type*}[MeasurableSpace Ω]
    (P:Measure Ω)[IsProbabilityMeasure P](X:Ω→ℝ)(hx:Measurable X)
    (ix:Integrable X P)(px:∀ᵐ w ∂P,0≤X w)
    {n:ℕ}(hn:2≤n)(c:Fin n→NNReal)(x:Fin n)
    (pos:0<revealedOrder (oneRandomStages (integralStage P X) c x)):
    24*revealedOrder (oneRandomStages (integralStage P X) c x)<
      25*hiddenOrder (oneRandomStages (integralStage P X) c x):=by
  let F:=integralStage P X
  have shape:=integrable_stage_shape P X hx ix px
  have hne:((Finset.univ:Finset (Fin n)).erase x).Nonempty:=by
    apply card_pos.mp
    rw [card_erase_of_mem (mem_univ x),card_univ,Fintype.card_fin];omega
  obtain ⟨b,hb,hm⟩:=Finset.exists_max_image (Finset.univ.erase x) c hne
  let U:=((Finset.univ:Finset (Fin n)).erase x).erase b
  have xu:x∉U:=by simp [U]
  have bu:b∉U:=by simp [U]
  have ub:∀ i∈U,(c i:ℝ)≤(c b:ℝ):=by
    intro i hi
    exact_mod_cast hm i (Finset.mem_erase.mp hi).2
  let M:=actualRecurrences F shape c x b (mem_erase.mp hb).1 U xu bu ub
  have E:insert b (insert x U)=(Finset.univ:Finset (Fin n)):=by
    ext i; simp [U];tauto
  have rp:0<M.RB U:=by
    change 0<revTest (oneRandomStages F c x) id (insert b (insert x U))
    rw [E];simpa [revTest,revealedOrder,F] using pos
  have H:=full_strict M shape (integral_shape_strict P X hx ix px) (NNReal.coe_nonneg _) ub U Subset.rfl rp
  change 24*revTest (oneRandomStages F c x) id (insert b (insert x U))<
    25*hidSet (oneRandomStages F c x) (insert b (insert x U)) at H
  rw [E] at H
  simpa [revTest,hidSet,revealedOrder,hiddenOrder,F] using H

#print axioms finite_strict_upper
#print axioms integral_shape_strict
#print axioms full_strict
#print axioms heterogeneous_one_random_integrable_strict
end
end HeterogeneousSure
end OrderValue
