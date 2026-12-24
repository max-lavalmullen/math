import MathProofs.OrderValueNeighbourhoodResult
namespace OrderValue
open MeasureTheory Filter
noncomputable section

/-- Deleting an exactly zero stage cannot change either protocol when
three other offers remain. Algebraically the fourth stage is the identity. -/
theorem hidden_id_three (F G:ℝ→ℝ):hF F G id=avgF F G:=by
  simp only [hF,avgF,pairF,id_eq,add_halves]
  ring

theorem fourth_id_values (F G J:ℝ→ℝ):
    h4F F G J id=hF F G J ∧ r4F F G J id=rF F G J:=by
  constructor
  · unfold h4F
    rw [hidden_id_three G J,hidden_id_three F J,hidden_id_three F G]
    rw [avgF_swap F J]
    simp only [id_eq]
    unfold hF
    ring
  · simp only [r4F,rF,pairF,id_eq]
    ring

/-- The expected payoff effect of inserting an independent nonnegative
offer of mean e is at most e in either information structure. -/
theorem small_fourth_deletion (F G J D:ℝ→ℝ)(e:ℝ)(ep:0≤e)
    (lf:StageLip F)(lg:StageLip G)(lj:StageLip J)(ld:StageLip D)
    (nf:∀ t,0≤t→0≤F t)(ng:∀ t,0≤t→0≤G t)(nj:∀ t,0≤t→0≤J t)
    (hd:∀ t,0≤t→|D t-t|≤e):
    |h4F F G J D-hF F G J|≤e ∧ |r4F F G J D-rF F G J|≤e:=by
  have P:=four_value_panel_error F G J id F G J D 0 0 0 e
    lf (by simp) (by intro;simp)
    lg (by simp) (by intro;simp)
    lj (by simp) (by intro;simp)
    ld (hd 0 le_rfl) (fun j=>hd _ (four_panel_nonneg F G J nf ng nj j))
  rw [(fourth_id_values F G J).1,(fourth_id_values F G J).2] at P
  simpa only [zero_add] using P

theorem integral_small_fourth_deletion {Ω:Type*}[MeasurableSpace Ω]
    (P:Fin 4→Measure Ω)[∀ i,IsProbabilityMeasure (P i)]
    (Y:Fin 4→Ω→ℝ)(yi:∀ i,Integrable (Y i) (P i))(yn:∀ i w,0≤Y i w):
    let F:=fun i=>integralStage (P i) (Y i)
    let e:=∫ w,Y 3 w ∂(P 3)
    |h4F (F 0) (F 1) (F 2) (F 3)-hF (F 0) (F 1) (F 2)|≤e ∧
    |r4F (F 0) (F 1) (F 2) (F 3)-rF (F 0) (F 1) (F 2)|≤e:=by
  dsimp only
  let F:=fun i=>integralStage (P i) (Y i)
  let e:=∫ w,Y 3 w ∂(P 3)
  have ep:0≤e:=integral_nonneg (yn 3)
  have L (i:Fin 4):StageLip (F i):=integral_stage_lip (P i) _ (yi i)
  have N (i:Fin 4)(t:ℝ)(ht:0≤t):0≤F i t:=ht.trans (integral_stage_dominates (P i) _ (yi i) t)
  have D:∀ t,0≤t→|F 3 t-t|≤e:=by
    intro t ht
    change |integralStage (P 3) (Y 3) t-t|≤e
    rw [fourth_excess_stage (P 3) (Y 3) (yi 3),show t+fourthExcess (P 3) (Y 3) t-t=fourthExcess (P 3) (Y 3) t by ring,
      abs_of_nonneg (fourth_excess_nonneg (P 3) _ t)]
    have H:=fourth_excess_antitone (P 3) _ (yi 3) ht
    rw [fourth_excess_mean (P 3) (Y 3) (Eventually.of_forall (yn 3))] at H
    exact H
  exact small_fourth_deletion (F 0) (F 1) (F 2) (F 3) e ep (L 0) (L 1) (L 2) (L 3) (N 0) (N 1) (N 2) D
#print axioms fourth_id_values
#print axioms integral_small_fourth_deletion
end
end OrderValue
