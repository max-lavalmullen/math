import MathProofs.OrderValueNeighbourhoodGood
import MathProofs.OrderValueKnotSequenceMargin
import MathProofs.OrderValueFiniteTangentProfile
import MathProofs.OrderValueFourAllPanelError
namespace OrderValue
open Set Filter Topology MeasureTheory Finset
noncomputable section

theorem knotBundleStage_lip {n:ℕ}(X:KnotBundle n)(i:Fin 3)
    (wp:∀ j,0≤X.w i j)(wm:∑ j,X.w i j=1):StageLip (knotBundleStage X i):=by
  intro t u
  have H:=signedProfile_lip (X.w i) (X.x i) wp wm t u
  change |X.z i+(∑ j,X.w i j*max (X.x i j) t)-(X.z i+∑ j,X.w i j*max (X.x i j) u)|≤_
  have E:X.z i+(∑ j,X.w i j*max (X.x i j) t)-(X.z i+∑ j,X.w i j*max (X.x i j) u)=
     signedProfile (X.w i) (X.x i) t-signedProfile (X.w i) (X.x i) u:=by unfold signedProfile;ring
  rwa [E]

theorem knotBundleStage_nonneg {n:ℕ}(X:KnotBundle n)(i:Fin 3)
    (wp:∀ j,0≤X.w i j)(zp:0≤X.z i)(t:ℝ)(ht:0≤t):0≤knotBundleStage X i t:=by
  exact add_nonneg zp (sum_nonneg (fun j _=>mul_nonneg (wp j) (ht.trans (le_max_right _ _))))

theorem stage_bound_from_mean (F:ℝ→ℝ)(lip:StageLip F)(nn:∀ t,0≤t→0≤F t)
    (m:ℝ)(hm:F 0≤m):∀ t,0≤t→0≤F t ∧ F t≤t+m:=by
  intro t ht
  have L:=lip t 0
  rw [sub_zero,abs_of_nonneg ht] at L
  exact ⟨nn t ht,by linarith only [(abs_le.mp L).2,hm]⟩

theorem bounded_mean_panel (F G H:ℝ→ℝ)
    (lF:StageLip F)(lG:StageLip G)(lH:StageLip H)
    (nF:∀ t,0≤t→0≤F t)(nG:∀ t,0≤t→0≤G t)(nH:∀ t,0≤t→0≤H t)
    (mF:F 0≤3/2)(mG:G 0≤3/2)(mH:H 0≤3/2):
    ∀ j,fourPanel F G H j∈Icc (0:ℝ) 5:=by
  have P:=four_panel_close_bounded F G H F G H (3/2) (3/2) (3/2) 0 0 0 5
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (stage_bound_from_mean F lF nF _ mF) lF (by intro;simp)
    (stage_bound_from_mean G lG nG _ mG) lG (by intro;simp)
    (stage_bound_from_mean H lH nH _ mH) lH (by intro;simp)
  exact fun j=>(P j).1

theorem grid_match_stopping_values {s:ℝ}{F:Fin 4→ℝ→ℝ}{X:KnotBundle 27}(h:GridMatch s F X)
    (dlip:StageLip (F 3)):
    h4F (knotBundleStage X 0) (knotBundleStage X 1) (knotBundleStage X 2) (F 3)=h4F (F 0) (F 1) (F 2) (F 3) ∧
    r4F (knotBundleStage X 0) (knotBundleStage X 1) (knotBundleStage X 2) (F 3)=r4F (F 0) (F 1) (F 2) (F 3):=by
  have P0:=grid_match_panel h 0
  have P1:=grid_match_panel h 1
  have P2:=grid_match_panel h 2
  have Z0:=grid_match_zero h 0
  have Z1:=grid_match_zero h 1
  have Z2:=grid_match_zero h 2
  have L (i:Fin 3):StageLip (knotBundleStage X i):=knotBundleStage_lip X i (h.wp i) (h.wm i)
  have z0:|knotBundleStage X 0 0-F 0 0|≤0:=by change |clusterStage (X.w 0) (X.x 0) (X.z 0) 0-F 0 0|≤0;rw [Z0];simp
  have z1:|knotBundleStage X 1 0-F 1 0|≤0:=by change |clusterStage (X.w 1) (X.x 1) (X.z 1) 0-F 1 0|≤0;rw [Z1];simp
  have z2:|knotBundleStage X 2 0-F 2 0|≤0:=by change |clusterStage (X.w 2) (X.x 2) (X.z 2) 0-F 2 0|≤0;rw [Z2];simp
  have p0:∀ i,|knotBundleStage X 0 (fourPanel (F 1) (F 2) (F 3) i)-F 0 (fourPanel (F 1) (F 2) (F 3) i)|≤0:=by
    intro i;change |clusterStage (X.w 0) (X.x 0) (X.z 0) (actualPanels F 0 i)-F 0 (actualPanels F 0 i)|≤0
    rw [P0 i];simp
  have p1:∀ i,|knotBundleStage X 1 (fourPanel (F 0) (F 2) (F 3) i)-F 1 (fourPanel (F 0) (F 2) (F 3) i)|≤0:=by
    intro i;change |clusterStage (X.w 1) (X.x 1) (X.z 1) (actualPanels F 1 i)-F 1 (actualPanels F 1 i)|≤0
    rw [P1 i];simp
  have p2:∀ i,|knotBundleStage X 2 (fourPanel (F 0) (F 1) (F 3) i)-F 2 (fourPanel (F 0) (F 1) (F 3) i)|≤0:=by
    intro i;change |clusterStage (X.w 2) (X.x 2) (X.z 2) (actualPanels F 2 i)-F 2 (actualPanels F 2 i)|≤0
    rw [P2 i];simp
  obtain ⟨H,R⟩:=four_value_panel_error (F 0) (F 1) (F 2) (F 3) (knotBundleStage X 0) (knotBundleStage X 1) (knotBundleStage X 2) (F 3)
    0 0 0 0 (L 0) z0 p0 (L 1) z1 p1 (L 2) z2 p2 dlip (by simp) (by intro j;simp)
  norm_num at H R
  exact ⟨sub_eq_zero.mp H,sub_eq_zero.mp R⟩

theorem grid_match_panel_bound {s:ℝ}{F:Fin 4→ℝ→ℝ}{X:KnotBundle 27}(h:GridMatch s F X)
    (dlip:StageLip (F 3))(dn:∀ t,0≤t→0≤F 3 t)(m:∀ i:Fin 4,F i 0≤3/2):
    ∀ j:Fin 19,fourPanel (knotBundleStage X 1) (knotBundleStage X 2) (F 3) j∈Icc (0:ℝ) 5 ∧
       fourPanel (knotBundleStage X 0) (knotBundleStage X 2) (F 3) j∈Icc (0:ℝ) 5 ∧
       fourPanel (knotBundleStage X 0) (knotBundleStage X 1) (F 3) j∈Icc (0:ℝ) 5:=by
  have L (i:Fin 3):StageLip (knotBundleStage X i):=knotBundleStage_lip X i (h.wp i) (h.wm i)
  have N (i:Fin 3):∀ t,0≤t→0≤knotBundleStage X i t:=knotBundleStage_nonneg X i (h.wp i) (h.zp i)
  have M (i:Fin 3):knotBundleStage X i 0≤3/2:=by
    change clusterStage (X.w i) (X.x i) (X.z i) 0≤3/2
    rw [grid_match_zero h i]
    exact m _
  intro j
  exact ⟨bounded_mean_panel _ _ _ (L 1) (L 2) dlip (N 1) (N 2) dn (M 1) (M 2) (m 3) j,
    bounded_mean_panel _ _ _ (L 0) (L 2) dlip (N 0) (N 2) dn (M 0) (M 2) (m 3) j,
    bounded_mean_panel _ _ _ (L 0) (L 1) dlip (N 0) (N 1) dn (M 0) (M 1) (m 3) j⟩

/-- An actual nonnegative integrable family, with arbitrary changes of
its shape, has a fixed labelled compactified representation at each
of the finitely many moving evaluation cutoffs. -/
theorem integral_grid_match {Ω:Type*}[MeasurableSpace Ω](P:Fin 4→Measure Ω)[∀ i,IsProbabilityMeasure (P i)]
    (Y:Fin 4→Ω→ℝ)(ym:∀ i,Measurable (Y i))(yi:∀ i,Integrable (Y i) (P i))(yn:∀ i w,0≤Y i w)
    (s:ℝ)(G:∀ i:Fin 3,∀ j:Fin 27,0≤actualGrid s (fun i=>integralStage (P i) (Y i)) i j ∧
      actualGrid s (fun i=>integralStage (P i) (Y i)) i j≤5):
    ∃ X:KnotBundle 27,GridMatch s (fun i=>integralStage (P i) (Y i)) X:=by
  let F:=fun i=>integralStage (P i) (Y i)
  have H (i:Fin 3):∃ (w:Fin 27→ℝ)(z:ℝ), (∀ j,0≤w j) ∧ (∑ j,w j)=1 ∧
      0≤z ∧ z=F (Fin.castAdd 1 i) 5-5 ∧
      ∀ j,F (Fin.castAdd 1 i) (actualGrid s F i j)=z+∑ l,w l*max (actualGrid s F i l) (actualGrid s F i j):=by
    apply integral_labelled_compact_match (P (Fin.castAdd 1 i)) (Y (Fin.castAdd 1 i)) (ym _) (yi _) (yn _) (actualGrid s F i) 5
      (fun j=>(G i j).1) (fun j=>(G i j).2)
    · exact ⟨Fin.natAdd 19 (0:Fin 8),by unfold actualGrid;rw [grid_guard];exact (guards_endpoints s i).1⟩
    · exact ⟨Fin.natAdd 19 (1:Fin 8),by unfold actualGrid;rw [grid_guard];exact (guards_endpoints s i).2⟩
  choose w z wp wm zp gh E using H
  let X:KnotBundle 27:=⟨w,actualGrid s F,z⟩
  exact ⟨X,⟨wp,wm,fun i j=>(G i j).1,fun i j=>(G i j).2,zp,fun _=>rfl,gh,fun i j=>(E i j).symm⟩⟩

/-- Arbitrary bounded stage-neighborhood: no fixed first-three law family,
no fixed fourth law, and no support or moment bounds beyond integrability.
The fourth mean e is the comparison scale. -/
theorem arbitrary_bounded_neighborhood_margin {Ω:Type*}[MeasurableSpace Ω](P:ℕ→Fin 4→Measure Ω)[∀ k i,IsProbabilityMeasure (P k i)]
    (Y:ℕ→Fin 4→Ω→ℝ)(ym:∀ k i,Measurable (Y k i))(yi:∀ k i,Integrable (Y k i) (P k i))
    (yn:∀ k i w,0≤Y k i w)(e:ℕ→ℝ)(M:ℝ)(Mp:0≤M)
    (ep:∀ᶠ k in atTop,0<e k)(et:Tendsto e atTop (𝓝 0))
    (me:∀ᶠ k in atTop,(∫ w,Y k 3 w ∂(P k 3))=e k)
    (near:∀ᶠ k in atTop,∀ (i:Fin 3) t,0≤t→t≤5→
      |integralStage (P k (Fin.castAdd 1 i)) (Y k (Fin.castAdd 1 i)) t-baseStages (Real.sqrt 102) (Fin.castAdd 1 i) t|≤M*e k):
    ∀ η>0,∀ᶠ k in atTop,
      let F:=fun i=>integralStage (P k i) (Y k i)
      0<r4F (F 0) (F 1) (F 2) (F 3) ∧ jointMargin/jointR0-η≤
       (h4F (F 0) (F 1) (F 2) (F 3)/r4F (F 0) (F 1) (F 2) (F 3)-jointRho)/e k:=by
  classical
  let s:=Real.sqrt (102:ℝ)
  let F (k:ℕ)(i:Fin 4):ℝ→ℝ:=integralStage (P k i) (Y k i)
  obtain ⟨hr,sl,su⟩:=base_sqrt_bounds
  have h:=sharp_base_facts s sl su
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
    |actualPanels (F k) i j-basePanels s i j|≤3*(M+1)*e k:=by
    filter_upwards [small,near,closeD,ep] with k hs hn hd ek
    exact neighborhood_panels s (e k) M h ek Mp hs (F k) (Lip k) (NN k) hn hd
  have hex:∀ᶠ k in atTop,∃ X:KnotBundle 27,GridMatch s (F k) X:=by
    filter_upwards [panels] with k hp
    exact integral_grid_match (P k) (Y k) (ym k) (yi k) (yn k) s
      (actual_grid_bounds s (F k) h (fun i j=>(hp i j).1))
  let X (k:ℕ):KnotBundle 27:=if h:∃ X:KnotBundle 27,GridMatch s (F k) X then Classical.choose h else ⟨fun _ _=>0,fun _ _=>0,fun _=>0⟩
  have Xh:∀ᶠ k in atTop,GridMatch s (F k) (X k):=by
    filter_upwards [hex] with k hk
    simp only [X,dif_pos hk]
    exact Classical.choose_spec hk
  have good:∀ᶠ k in atTop,KnotGood (X k) (fixedKnotLabels s) s 5 (e k) (100*(M+1)):=by
    filter_upwards [Xh,small,near,panels,ep] with k xh sm nh ph ek
    exact neighborhood_grid_good s (e k) M h hr sl su ek Mp sm (F k) (X k) xh (fun i j=>(ph i j).2) nh
  have dlip:∀ᶠ k in atTop,StageLip (jointStageD (g k) (e k)):=G.mono fun k h=>h.symm ▸ Lip k 3
  have meanBound:∀ᶠ k in atTop,∀ i:Fin 4,F k i 0≤3/2:=by
    filter_upwards [near,small,ep,me] with k nh sm ek mk i
    obtain ⟨bA,bB,bC,_⟩:=base_bounds s h
    fin_cases i
    · have E:=nh 0 0 (by norm_num) (by norm_num)
      have H:baseA s 0≤1:=by simpa using (bA 0 (by norm_num)).2
      change F k 0 0≤_
      change |F k 0 0-baseA s 0|≤M*e k at E
      nlinarith only [(abs_le.mp E).2,H,sm,mul_nonneg Mp ek.le,ek]
    · have E:=nh 1 0 (by norm_num) (by norm_num)
      have H:baseB s 0≤1:=by simpa using (bB 0 (by norm_num)).2
      change F k 1 0≤_
      change |F k 1 0-baseB s 0|≤M*e k at E
      nlinarith only [(abs_le.mp E).2,H,sm,mul_nonneg Mp ek.le,ek]
    · have E:=nh 2 0 (by norm_num) (by norm_num)
      have H:baseC 0≤1:=by simpa using (bC 0 (by norm_num)).2
      change F k 2 0≤_
      change |F k 2 0-baseC 0|≤M*e k at E
      nlinarith only [(abs_le.mp E).2,H,sm,mul_nonneg Mp ek.le,ek]
    · have E:F k 3 0=e k:=by
        change integralStage (P k 3) (Y k 3) 0=e k
        unfold integralStage
        rw [show (fun w=>max (Y k 3 w) 0)=Y k 3 by funext w;exact max_eq_left (yn k 3 w),mk]
      change F k 3 0≤_
      rw [E]
      nlinarith only [sm,mul_nonneg Mp ek.le,ek]
  have pb:∀ᶠ k in atTop,∀ j:Fin 19,
    fourPanel (knotBundleStage (X k) 1) (knotBundleStage (X k) 2) (jointStageD (g k) (e k)) j∈Icc (0:ℝ) 5 ∧
    fourPanel (knotBundleStage (X k) 0) (knotBundleStage (X k) 2) (jointStageD (g k) (e k)) j∈Icc (0:ℝ) 5 ∧
    fourPanel (knotBundleStage (X k) 0) (knotBundleStage (X k) 1) (jointStageD (g k) (e k)) j∈Icc (0:ℝ) 5:=by
    filter_upwards [Xh,G,meanBound] with k xh ge mb
    rw [ge]
    exact grid_match_panel_bound xh (Lip k 3) (NN k 3) mb
  intro η ηp
  have R:=knot_sequence_margin X (fixedKnotLabels s) 5 (100*(M+1)) e g (by norm_num) (by positivity) ep et gp dlip good pb η ηp
  filter_upwards [R,Xh,G] with k r xh ge
  rw [ge] at r
  obtain ⟨hv,rv⟩:=grid_match_stopping_values xh (Lip k 3)
  rw [hv,rv] at r
  exact r

#print axioms grid_match_stopping_values
#print axioms integral_grid_match
#print axioms arbitrary_bounded_neighborhood_margin
end
end OrderValue
