import MathProofs.OrderValueMovingGood
import MathProofs.OrderValueNeighbourhoodResult
namespace OrderValue
open Set Filter Topology MeasureTheory Finset
noncomputable section
theorem moving_grid_match_stopping_values {s:ℝ}{F:Fin 4→ℝ→ℝ}{X:KnotBundle 27}(h:MovingGridMatch s F X)
    (dlip:StageLip (F 3)):
    h4F (knotBundleStage X 0) (knotBundleStage X 1) (knotBundleStage X 2) (F 3)=h4F (F 0) (F 1) (F 2) (F 3) ∧
    r4F (knotBundleStage X 0) (knotBundleStage X 1) (knotBundleStage X 2) (F 3)=r4F (F 0) (F 1) (F 2) (F 3):=by
  have P0:=moving_grid_match_panel h 0
  have P1:=moving_grid_match_panel h 1
  have P2:=moving_grid_match_panel h 2
  have Z0:=moving_grid_match_zero h 0
  have Z1:=moving_grid_match_zero h 1
  have Z2:=moving_grid_match_zero h 2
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

theorem moving_grid_match_panel_bound {s:ℝ}{F:Fin 4→ℝ→ℝ}{X:KnotBundle 27}(h:MovingGridMatch s F X)
    (dlip:StageLip (F 3))(dn:∀ t,0≤t→0≤F 3 t)(m:∀ i:Fin 4,F i 0≤3/2):
    ∀ j:Fin 19,fourPanel (knotBundleStage X 1) (knotBundleStage X 2) (F 3) j∈Icc (0:ℝ) 5 ∧
       fourPanel (knotBundleStage X 0) (knotBundleStage X 2) (F 3) j∈Icc (0:ℝ) 5 ∧
       fourPanel (knotBundleStage X 0) (knotBundleStage X 1) (F 3) j∈Icc (0:ℝ) 5:=by
  have L (i:Fin 3):StageLip (knotBundleStage X i):=knotBundleStage_lip X i (h.wp i) (h.wm i)
  have N (i:Fin 3):∀ t,0≤t→0≤knotBundleStage X i t:=knotBundleStage_nonneg X i (h.wp i) (h.zp i)
  have M (i:Fin 3):knotBundleStage X i 0≤3/2:=by
    change clusterStage (X.w i) (X.x i) (X.z i) 0≤3/2
    rw [moving_grid_match_zero h i]
    exact m _
  intro j
  exact ⟨bounded_mean_panel _ _ _ (L 1) (L 2) dlip (N 1) (N 2) dn (M 1) (M 2) (m 3) j,
    bounded_mean_panel _ _ _ (L 0) (L 2) dlip (N 0) (N 2) dn (M 0) (M 2) (m 3) j,
    bounded_mean_panel _ _ _ (L 0) (L 1) dlip (N 0) (N 1) dn (M 0) (M 1) (m 3) j⟩

/-- An actual nonnegative integrable family, with arbitrary changes of
its shape, has a fixed labelled compactified representation at each
of the finitely many moving evaluation cutoffs. -/
theorem moving_integral_grid_match {Ω:Type*}[MeasurableSpace Ω](P:Fin 4→Measure Ω)[∀ i,IsProbabilityMeasure (P i)]
    (Y:Fin 4→Ω→ℝ)(ym:∀ i,Measurable (Y i))(yi:∀ i,Integrable (Y i) (P i))(yn:∀ i w,0≤Y i w)
    (s:ℝ)(G:∀ i:Fin 3,∀ j:Fin 27,0≤movingActualGrid s (fun i=>integralStage (P i) (Y i)) i j ∧
      movingActualGrid s (fun i=>integralStage (P i) (Y i)) i j≤5):
    ∃ X:KnotBundle 27,MovingGridMatch s (fun i=>integralStage (P i) (Y i)) X:=by
  let F:=fun i=>integralStage (P i) (Y i)
  have H (i:Fin 3):∃ (w:Fin 27→ℝ)(z:ℝ), (∀ j,0≤w j) ∧ (∑ j,w j)=1 ∧
      0≤z ∧ z=F (Fin.castAdd 1 i) 5-5 ∧
      ∀ j,F (Fin.castAdd 1 i) (movingActualGrid s F i j)=z+∑ l,w l*max (movingActualGrid s F i l) (movingActualGrid s F i j):=by
    apply integral_labelled_compact_match (P (Fin.castAdd 1 i)) (Y (Fin.castAdd 1 i)) (ym _) (yi _) (yn _) (movingActualGrid s F i) 5
      (fun j=>(G i j).1) (fun j=>(G i j).2)
    · exact ⟨Fin.natAdd 19 (0:Fin 8),by unfold movingActualGrid;rw [grid_guard];exact (moving_guards_endpoints s i).1⟩
    · exact ⟨Fin.natAdd 19 (1:Fin 8),by unfold movingActualGrid;rw [grid_guard];exact (moving_guards_endpoints s i).2⟩
  choose w z wp wm zp gh E using H
  let X:KnotBundle 27:=⟨w,movingActualGrid s F,z⟩
  exact ⟨X,⟨wp,wm,fun i j=>(G i j).1,fun i j=>(G i j).2,zp,fun _=>rfl,gh,fun i j=>(E i j).symm⟩⟩


#print axioms moving_grid_match_stopping_values
#print axioms moving_integral_grid_match
end
end OrderValue
