import MathProofs.OrderValueNeighbourhoodGrid
namespace OrderValue
open Set Finset
noncomputable section

/-- The selected compactification matches all original continuation
cutoffs and the fixed guard points. -/
structure GridMatch (s:ℝ)(F:Fin 4→ℝ→ℝ)(X:KnotBundle 27):Prop where
  wp:∀ i j,0≤X.w i j
  wm:∀ i,∑ j,X.w i j=1
  xpos:∀ i j,0≤X.x i j
  xcap:∀ i j,X.x i j≤5
  zp:∀ i,0≤X.z i
  xeq:∀ i,X.x i=actualGrid s F i
  ghost:∀ i,X.z i=F (Fin.castAdd 1 i) 5-5
  match_grid:∀ i j,clusterStage (X.w i) (X.x i) (X.z i) (actualGrid s F i j)=F (Fin.castAdd 1 i) (actualGrid s F i j)

theorem grid_match_guard {s:ℝ}{F:Fin 4→ℝ→ℝ}{X:KnotBundle 27}(h:GridMatch s F X)
    (i:Fin 3)(j:Fin 8):
    clusterStage (X.w i) (X.x i) (X.z i) (baseGuards s i j)=F (Fin.castAdd 1 i) (baseGuards s i j):=by
  have E:=h.match_grid i (Fin.natAdd 19 j)
  simpa only [actualGrid,grid_guard] using E

theorem grid_match_panel {s:ℝ}{F:Fin 4→ℝ→ℝ}{X:KnotBundle 27}(h:GridMatch s F X)
    (i:Fin 3)(j:Fin 19):
    clusterStage (X.w i) (X.x i) (X.z i) (actualPanels F i j)=F (Fin.castAdd 1 i) (actualPanels F i j):=by
  have E:=h.match_grid i (Fin.castAdd 8 j)
  simpa only [actualGrid,grid_panel] using E

theorem grid_match_zero {s:ℝ}{F:Fin 4→ℝ→ℝ}{X:KnotBundle 27}(h:GridMatch s F X)(i:Fin 3):
    clusterStage (X.w i) (X.x i) (X.z i) 0=F (Fin.castAdd 1 i) 0:=by
  simpa only [(guards_endpoints s i).1] using grid_match_guard h i 0

/-- A small stage-neighborhood gives the bounded cluster mass and
displacement conditions for the finite compactification. -/
theorem neighborhood_grid_good (s e M:ℝ)(h:SharpBaseFacts s)(hr:s^2=102)
    (sl:(10099504938:ℝ)/10^9≤s)(su:s≤(10099504939:ℝ)/10^9)
    (ep:0<e)(Mp:0≤M)(small:100*(M+1)*e≤1/100)
    (F:Fin 4→ℝ→ℝ)(X:KnotBundle 27)(Xh:GridMatch s F X)
    (P:∀ i:Fin 3,∀ j:Fin 19,|actualPanels F i j-basePanels s i j|≤3*(M+1)*e)
    (close:∀ (i:Fin 3) t,0≤t→t≤5→|F (Fin.castAdd 1 i) t-baseStages s (Fin.castAdd 1 i) t|≤M*e):
    KnotGood X (fixedKnotLabels s) s 5 e (100*(M+1)):=by
  let d:ℝ:=3*(M+1)*e
  let N:ℝ:=100*(M+1)
  have dp:0≤d:=by dsimp [d];positivity
  have dr:d≤1/10:=by dsimp [d];nlinarith only [small,ep,Mp]
  have dN:d≤N*e:=by dsimp [d,N];nlinarith only [mul_nonneg Mp ep.le,ep]
  have massErr:(d+4*(M*e))/(1/10)≤N*e:=by dsimp [d,N];nlinarith only [mul_nonneg Mp ep.le,ep]
  have Me:M*e≤N*e:=by dsimp [N];nlinarith only [mul_nonneg Mp ep.le,ep]
  obtain ⟨PA,PL,PH,PC⟩:=base_panel_atom_separated s hr sl su
  obtain ⟨GA,GL,GH,GC⟩:=guard_separated s h
  have Q (i:Fin 3)(j:Fin 27):X.x i j=actualGrid s F i j:=congrFun (Xh.xeq i) j
  have NA:=grid_near_far (actualPanels F 0) (basePanels s 0) guardA 0 d (1/10) dp (by norm_num) dr (P 0) (by
    intro i
    rw [show (2:ℝ)*(1/10)=1/5 by norm_num]
    simpa [basePanels,sub_zero] using PA i) GA
  have NL:=grid_near_far (actualPanels F 1) (basePanels s 1) (guardB s) (jLo s) d (1/10) dp (by norm_num) dr (P 1) (by
    intro i
    rw [show (2:ℝ)*(1/10)=1/5 by norm_num]
    simpa [basePanels] using PL i) GL
  have NH:=grid_near_far (actualPanels F 1) (basePanels s 1) (guardB s) (jHi s) d (1/10) dp (by norm_num) dr (P 1) (by
    intro i
    rw [show (2:ℝ)*(1/10)=1/5 by norm_num]
    simpa [basePanels] using PH i) GH
  have NC:=grid_near_far (actualPanels F 2) (basePanels s 2) guardC 1 d (1/10) dp (by norm_num) dr (P 2) (by
    intro i
    rw [show (2:ℝ)*(1/10)=1/5 by norm_num]
    simpa [basePanels] using PC i) GC
  let L:=fixedKnotLabels s
  have nA:∀ j,L.A j=some 0→|X.x 0 j-0|≤d:=by
    intro j h
    rw [Q]
    exact NA.1 j ((fixed_labels_A s j).mp h)
  have fA:∀ j,L.A j≠some 0→1/10≤|X.x 0 j-0|:=by
    intro j h
    rw [Q]
    exact NA.2 j (fun z=>h ((fixed_labels_A s j).mpr z))
  have nL:∀ j,L.B j=some 0→|X.x 1 j-jLo s|≤d:=by
    intro j h
    rw [Q]
    exact NL.1 j ((fixed_labels_BL s j).mp h)
  have fL:∀ j,L.B j≠some 0→1/10≤|X.x 1 j-jLo s|:=by
    intro j h
    rw [Q]
    exact NL.2 j (fun z=>h ((fixed_labels_BL s j).mpr z))
  have nH:∀ j,L.B j=some 1→|X.x 1 j-jHi s|≤d:=by
    intro j hh
    rw [Q]
    exact NH.1 j ((fixed_labels_BH s j h).mp hh)
  have fH:∀ j,L.B j≠some 1→1/10≤|X.x 1 j-jHi s|:=by
    intro j hh
    rw [Q]
    exact NH.2 j (fun z=>hh ((fixed_labels_BH s j h).mpr z))
  have nC:∀ j,L.C j=some 0→|X.x 2 j-1|≤d:=by
    intro j hh
    rw [Q]
    exact NC.1 j ((fixed_labels_C s j).mp hh)
  have fC:∀ j,L.C j≠some 0→1/10≤|X.x 2 j-1|:=by
    intro j hh
    rw [Q]
    exact NC.2 j (fun z=>hh ((fixed_labels_C s j).mpr z))
  have E0 (i:Fin 3)(j:Fin 8):|clusterStage (X.w i) (X.x i) (X.z i) (baseGuards s i j)-baseStages s (Fin.castAdd 1 i) (baseGuards s i j)|≤M*e:=by
    rw [grid_match_guard Xh i j]
    obtain ⟨gA,gB,gC⟩:=guard_bounds s h
    apply close
    · fin_cases i
      · exact (gA j).1
      · exact (gB j).1
      · exact (gC j).1
    · fin_cases i
      · exact (gA j).2
      · exact (gB j).2
      · exact (gC j).2
  have eA0:|clusterStage (X.w 0) (X.x 0) (X.z 0) 0-baseA s 0|≤M*e:=E0 0 0
  have eAr:|clusterStage (X.w 0) (X.x 0) (X.z 0) (1/10)-baseA s (1/10)|≤M*e:=E0 0 3
  have eAl:|clusterStage (X.w 0) (X.x 0) (X.z 0) (-1/10)-baseA s (-1/10)|≤M*e:=by
    rw [clusterStage_nonpos _ _ _ _ (Xh.xpos 0) (by norm_num),show baseA s (-1/10)=baseA s 0 by unfold baseA;norm_num [max_eq_left]]
    exact eA0
  have eL0:|clusterStage (X.w 1) (X.x 1) (X.z 1) (jLo s)-baseB s (jLo s)|≤M*e:=E0 1 2
  have eLl:|clusterStage (X.w 1) (X.x 1) (X.z 1) (jLo s-1/10)-baseB s (jLo s-1/10)|≤M*e:=E0 1 3
  have eLr:|clusterStage (X.w 1) (X.x 1) (X.z 1) (jLo s+1/10)-baseB s (jLo s+1/10)|≤M*e:=E0 1 4
  have eH0:|clusterStage (X.w 1) (X.x 1) (X.z 1) (jHi s)-baseB s (jHi s)|≤M*e:=E0 1 5
  have eHl:|clusterStage (X.w 1) (X.x 1) (X.z 1) (jHi s-1/10)-baseB s (jHi s-1/10)|≤M*e:=E0 1 6
  have eHr:|clusterStage (X.w 1) (X.x 1) (X.z 1) (jHi s+1/10)-baseB s (jHi s+1/10)|≤M*e:=E0 1 7
  have eC0:|clusterStage (X.w 2) (X.x 2) (X.z 2) 1-baseC 1|≤M*e:=E0 2 2
  have eCl:|clusterStage (X.w 2) (X.x 2) (X.z 2) (1-1/10)-baseC (1-1/10)|≤M*e:=E0 2 3
  have eCr:|clusterStage (X.w 2) (X.x 2) (X.z 2) (1+1/10)-baseC (1+1/10)|≤M*e:=E0 2 4
  obtain ⟨BA,BL,BH,BC⟩:=base_tent_values s h
  have MA:|labelledMass (X.w 0) L.A 0-1|≤N*e:=by
    have H:=grid_tent_cluster_error (X.w 0) (X.x 0) (fun j=>decide (L.A j=some 0))
      (X.z 0) 0 (1/10) d (M*e) 1 (baseA s) (by norm_num) dp (mul_nonneg Mp ep.le)
      (Xh.wp 0) (Xh.wm 0)
      (fun j hj=>nA j (of_decide_eq_true hj)) (fun j hj=>fA j (of_decide_eq_false hj))
      (by simpa only [zero_sub,neg_div] using eAl) (by simpa using eA0) (by simpa only [zero_add] using eAr)
      (by simpa only [zero_add,zero_sub,mul_one,neg_div] using BA)
    simpa only [labelledMass,decide_eq_true_eq] using H.trans massErr
  have ML:|labelledMass (X.w 1) L.B 0-(1-jQ s)|≤N*e:=by
    have H:=grid_tent_cluster_error (X.w 1) (X.x 1) (fun j=>decide (L.B j=some 0))
      (X.z 1) (jLo s) (1/10) d (M*e) (1-jQ s) (baseB s) (by norm_num) dp (mul_nonneg Mp ep.le)
      (Xh.wp 1) (Xh.wm 1)
      (fun j hj=>nL j (of_decide_eq_true hj)) (fun j hj=>fL j (of_decide_eq_false hj))
      eLl eL0 eLr BL
    simpa only [labelledMass,decide_eq_true_eq] using H.trans massErr
  have MH:|labelledMass (X.w 1) L.B 1-jQ s|≤N*e:=by
    have H:=grid_tent_cluster_error (X.w 1) (X.x 1) (fun j=>decide (L.B j=some 1))
      (X.z 1) (jHi s) (1/10) d (M*e) (jQ s) (baseB s) (by norm_num) dp (mul_nonneg Mp ep.le)
      (Xh.wp 1) (Xh.wm 1)
      (fun j hj=>nH j (of_decide_eq_true hj)) (fun j hj=>fH j (of_decide_eq_false hj))
      eHl eH0 eHr BH
    simpa only [labelledMass,decide_eq_true_eq] using H.trans massErr
  have MC:|labelledMass (X.w 2) L.C 0-1|≤N*e:=by
    have H:=grid_tent_cluster_error (X.w 2) (X.x 2) (fun j=>decide (L.C j=some 0))
      (X.z 2) 1 (1/10) d (M*e) 1 baseC (by norm_num) dp (mul_nonneg Mp ep.le)
      (Xh.wp 2) (Xh.wm 2)
      (fun j hj=>nC j (of_decide_eq_true hj)) (fun j hj=>fC j (of_decide_eq_false hj))
      eCl eC0 eCr (by simpa only [mul_one] using BC)
    simpa only [labelledMass,decide_eq_true_eq] using H.trans massErr
  obtain ⟨zA,zB,zC⟩:=base_ghost_values s h
  have Z (i:Fin 3):|X.z i-(baseStages s (Fin.castAdd 1 i) 5-5)|≤M*e:=by
    rw [Xh.ghost,show F (Fin.castAdd 1 i) 5-5-(baseStages s (Fin.castAdd 1 i) 5-5)=F (Fin.castAdd 1 i) 5-baseStages s (Fin.castAdd 1 i) 5 by ring]
    exact close i 5 (by norm_num) (by norm_num)
  have ZA:|X.z 0-jLo s|≤N*e:=by
    have H:=Z 0
    change |X.z 0-(baseA s 5-5)|≤M*e at H
    rw [zA] at H
    exact H.trans Me
  have ZB:|X.z 1|≤N*e:=by
    have H:=Z 1
    change |X.z 1-(baseB s 5-5)|≤M*e at H
    rw [zB,sub_zero] at H
    exact H.trans Me
  have ZC:|X.z 2|≤N*e:=by
    have H:=Z 2
    change |X.z 2-(baseC 5-5)|≤M*e at H
    rw [zC,sub_zero] at H
    exact H.trans Me
  have sn:N*e≤1/100:=small
  have q0:=h.qLo;have q1:=h.qHi
  exact ⟨Xh.wp,Xh.wm,Xh.xpos,Xh.xcap,Xh.zp,MA,ML,MH,MC,
    (fun j h=>by simpa only [sub_zero] using (nA j h).trans dN),
    (fun j h=>(nL j h).trans dN),(fun j h=>(nH j h).trans dN),(fun j h=>(nC j h).trans dN),
    ZA,ZB,ZC,
    (by linarith only [(abs_le.mp MA).1,sn]),
    (by linarith only [(abs_le.mp ML).1,sn,q1]),
    (by linarith only [(abs_le.mp MH).1,sn,q0]),
    (by linarith only [(abs_le.mp MC).1,sn]),
    (by linarith only [(abs_le.mp ML).1,(abs_le.mp MH).1,sn])⟩

#print axioms neighborhood_grid_good
end
end OrderValue
