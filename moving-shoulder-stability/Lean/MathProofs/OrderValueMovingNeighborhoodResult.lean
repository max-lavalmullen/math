import MathProofs.OrderValueMovingMatch
import MathProofs.OrderValueMovingModelMargin
namespace OrderValue
open Set Filter Topology MeasureTheory Finset
noncomputable section
/-- Arbitrary stage-neighborhood of a moving shoulder, which may move
at any rate relative to the small fourth mean. -/
theorem arbitrary_moving_shoulder_margin {Ω:Type*}[MeasurableSpace Ω](P:ℕ→Fin 4→Measure Ω)[∀ k i,IsProbabilityMeasure (P k i)]
    (Y:ℕ→Fin 4→Ω→ℝ)(ym:∀ k i,Measurable (Y k i))(yi:∀ k i,Integrable (Y k i) (P k i))
    (yn:∀ k i w,0≤Y k i w)(e a:ℕ→ℝ)(M:ℝ)(Mp:0≤M)
    (ha:Tendsto a atTop (𝓝 shoulderStar))(band:∀ᶠ k in atTop,53/100≤a k ∧ a k≤56/100)
    (ep:∀ᶠ k in atTop,0<e k)(et:Tendsto e atTop (𝓝 0))
    (me:∀ᶠ k in atTop,(∫ w,Y k 3 w ∂(P k 3))=e k)
    (near:∀ᶠ k in atTop,∀ (i:Fin 3) t,0≤t→t≤5→
      |integralStage (P k (Fin.castAdd 1 i)) (Y k (Fin.castAdd 1 i)) t-movingBaseStages (a k) (Fin.castAdd 1 i) t|≤M*e k):
    ∀ η>0,∀ᶠ k in atTop,
      let F:=fun i=>integralStage (P k i) (Y k i)
      0<r4F (F 0) (F 1) (F 2) (F 3) ∧ jointMargin/jointR0-η≤
       (h4F (F 0) (F 1) (F 2) (F 3)/r4F (F 0) (F 1) (F 2) (F 3)-jointRho)/e k:=by
  classical
  let F (k:ℕ)(i:Fin 4):ℝ→ℝ:=integralStage (P k i) (Y k i)
  let g (k:ℕ)(t:ℝ):ℝ:=fourthExcess (P k 3) (Y k 3) t/e k
  have Lip (k:ℕ)(i:Fin 4):StageLip (F k i):=integral_stage_lip (P k i) _ (yi k i)
  have NN (k:ℕ)(i:Fin 4)(t:ℝ)(ht:0≤t):0≤F k i t:=ht.trans (integral_stage_dominates (P k i) _ (yi k i) t)
  have small:∀ᶠ k in atTop,100*(M+1)*e k≤1/100:=by
    have H:Tendsto (fun k=>100*(M+1)*e k) atTop (𝓝 0):=by simpa using et.const_mul (100*(M+1))
    exact (H.eventually_lt_const (show (0:ℝ)<1/100 by norm_num)).mono fun _ h=>h.le
  have gp:∀ᶠ k in atTop,FourthProfile (g k):=by
    filter_upwards [me,ep] with k mk ek
    have H:=normalized_fourth_profile (P k 3) (Y k 3) (yi k 3) (Eventually.of_forall (yn k 3)) (by rw [mk];exact ek)
    rw [mk] at H
    exact H
  have G:∀ᶠ k in atTop,jointStageD (g k) (e k)=F k 3:=by
    filter_upwards [ep,me] with k ek mk
    funext t
    change jointStageD (g k) (e k) t=integralStage (P k 3) (Y k 3) t
    rw [fourth_excess_stage (P k 3) (Y k 3) (yi k 3)]
    unfold jointStageD
    dsimp [g]
    field_simp
  have closeD:∀ᶠ k in atTop,∀ t,0≤t→t≤5→|F k 3 t-baseD t|≤e k:=by
    filter_upwards [me,ep] with k mk ek t ht _
    change |integralStage (P k 3) (Y k 3) t-max 0 t|≤e k
    rw [max_eq_right ht,fourth_excess_stage (P k 3) (Y k 3) (yi k 3),show t+fourthExcess (P k 3) (Y k 3) t-t=fourthExcess (P k 3) (Y k 3) t by ring,abs_of_nonneg (fourth_excess_nonneg (P k 3) _ t)]
    have H:=fourth_excess_antitone (P k 3) _ (yi k 3) ht
    rw [fourth_excess_mean (P k 3) (Y k 3) (Eventually.of_forall (yn k 3)),mk] at H
    exact H
  have panels:∀ᶠ k in atTop,∀ i:Fin 3,∀ j:Fin 19,
    (0≤actualPanels (F k) i j ∧ actualPanels (F k) i j≤5) ∧
    |actualPanels (F k) i j-movingBasePanels (a k) i j|≤3*(M+1)*e k:=by
    filter_upwards [small,near,closeD,ep,band] with k hs hn hd ek ab
    exact moving_neighborhood_panels (a k) (e k) M (moving_base_facts (a k) ab.1 ab.2) ek Mp hs (F k) (Lip k) (NN k) hn hd
  have hex:∀ᶠ k in atTop,∃ X:KnotBundle 27,MovingGridMatch (a k) (F k) X:=by
    filter_upwards [panels,band] with k hp ab
    exact moving_integral_grid_match (P k) (Y k) (ym k) (yi k) (yn k) (a k)
      (moving_actual_grid_bounds (a k) (F k) (moving_base_facts (a k) ab.1 ab.2) (fun i j=>(hp i j).1))
  let X (k:ℕ):KnotBundle 27:=if h:∃ X:KnotBundle 27,MovingGridMatch (a k) (F k) X then Classical.choose h else ⟨fun _ _=>0,fun _ _=>0,fun _=>0⟩
  have Xh:∀ᶠ k in atTop,MovingGridMatch (a k) (F k) (X k):=by
    filter_upwards [hex] with k hk
    simp only [X,dif_pos hk]
    exact Classical.choose_spec hk
  have good:∀ᶠ k in atTop,MovingKnotGood (X k) (movingKnotLabels (a k)) (a k) 5 (e k) (100*(M+1)):=by
    filter_upwards [Xh,small,near,panels,ep,band] with k xh sm nh ph ek ab
    exact moving_neighborhood_grid_good (a k) (e k) M (moving_base_facts (a k) ab.1 ab.2) ab.1 ab.2 ek Mp sm (F k) (X k) xh (fun i j=>(ph i j).2) nh
  have dlip:∀ᶠ k in atTop,StageLip (jointStageD (g k) (e k)):=G.mono fun k h=>h.symm ▸ Lip k 3

  let D k:=movingKnotDirection (X k) (movingKnotLabels (a k)) (a k) (e k)
  have Dv:∀ᶠ k in atTop,DirectionValid (D k) 5:=by
    filter_upwards [good,ep] with k hk ek
    exact moving_knot_direction_valid (X k) _ (a k) 5 (e k) _ ek hk
  have Db:∀ᶠ k in atTop,∀ j,|D k j|≤1+5+6*(100*(M+1)):=by
    filter_upwards [good,ep,band] with k hk ek ab
    obtain ⟨ql,qu⟩:=moving_weight_bounds (a k) ab.1 ab.2
    exact moving_knot_direction_coordinates (X k) _ (a k) 5 (e k) _ ek (by positivity) (by norm_num) (by linarith) (by linarith) hk
  have eq:∀ᶠ k in atTop,knotBundleStage (X k) 0=movingCompactA (a k) (D k) (e k) ∧
     knotBundleStage (X k) 1=movingCompactB (a k) (D k) (e k) ∧ knotBundleStage (X k) 2=compactC (D k) (e k):=by
    filter_upwards [good,ep] with k hk ek
    refine ⟨?_,?_,?_⟩ <;> funext t
    · exact (moving_knot_direction_stage_exact (X k) _ (a k) 5 (e k) _ ek hk t).1
    · exact (moving_knot_direction_stage_exact (X k) _ (a k) 5 (e k) _ ek hk t).2.1
    · exact (moving_knot_direction_stage_exact (X k) _ (a k) 5 (e k) _ ek hk t).2.2
  intro η ηp
  have R:=moving_model_margin D (1+5+6*(100*(M+1))) e a g Dv Db ha band ep et gp dlip η ηp
  filter_upwards [R,Xh,G,eq] with k r xh ge eqk
  rw [←eqk.1,←eqk.2.1,←eqk.2.2,ge] at r
  obtain ⟨hv,rv⟩:=moving_grid_match_stopping_values xh (Lip k 3)
  rw [hv,rv] at r
  exact r

#print axioms arbitrary_moving_shoulder_margin
end
end OrderValue
