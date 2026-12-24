import MathProofs.OrderValueCompactPanelBounds
import MathProofs.OrderValueMovingStageJet
import MathProofs.OrderValueMovingStar
namespace OrderValue
open Filter Topology Set Finset
noncomputable section

theorem fixed_moving_compact_eq {n:ℕ}(D:FDirection n)(e:ℝ):
    movingCompactA shoulderStar D e=compactA (Real.sqrt 102) D e ∧
    movingCompactB shoulderStar D e=compactB (Real.sqrt 102) D e:=by
  refine ⟨rfl,?_⟩
  funext t
  unfold movingCompactB compactB
  rw [moving_weight_star,moving_hi_star]
  rfl

theorem fixed_compact_panel_eventual {n:ℕ}(D:ℕ→FDirection n)(d0:FDirection n)(K:ℝ)
    (e:ℕ→ℝ)(g:ℕ→ℝ→ℝ)
    (h:∀ᶠ k in atTop,DirectionValid (D k) K)(hd:DirectionValid d0 K)
    (hv:∀ j,Tendsto (fun k=>D k j) atTop (𝓝 (d0 j)))
    (ep:∀ᶠ k in atTop,0<e k)(et:Tendsto e atTop (𝓝 0))
    (gp:∀ᶠ k in atTop,FourthProfile (g k))
    (dlip:∀ᶠ k in atTop,StageLip (jointStageD (g k) (e k))):
    let s:=Real.sqrt (102:ℝ)
    let A:=fun k=>compactA s (D k) (e k)
    let B:=fun k=>compactB s (D k) (e k)
    let C:=fun k=>compactC (D k) (e k)
    let E:=fun k=>jointStageD (g k) (e k)
    ∀ᶠ k in atTop,∀ i:Fin 19,
       fourPanel (B k) (C k) (E k) i∈Icc (0:ℝ) 5 ∧
       fourPanel (A k) (C k) (E k) i∈Icc (0:ℝ) 5 ∧
       fourPanel (A k) (B k) (E k) i∈Icc (0:ℝ) 5:=by
  dsimp only
  let s:=Real.sqrt (102:ℝ)
  let A:=fun k=>compactA s (D k) (e k)
  let B:=fun k=>compactB s (D k) (e k)
  let C:=fun k=>compactC (D k) (e k)
  let E:=fun k=>jointStageD (g k) (e k)
  obtain ⟨al,au⟩:=shoulder_star_band
  obtain ⟨ql,qu⟩:=moving_weight_bounds shoulderStar al au
  have q0:0<jQ s:=by rw [←moving_weight_star];linarith
  have q1:jQ s<1:=by rw [←moving_weight_star];linarith
  have a0:0<jLo s:=by change 0<shoulderStar;linarith
  have L (i:Fin 3):Tendsto (fun k=>e k*dLam (D k) i) atTop (𝓝 0):=by
    have H:Tendsto (fun k=>dLam (D k) i) atTop (𝓝 (dLam d0 i)):=tendsto_finset_sum _ (fun j _=>hv _)
    simpa using et.mul H
  have Q:Tendsto (fun k=>jQ s+e k*dDq (D k)) atTop (𝓝 (jQ s)):=by
    have H:=et.mul (hv (.inr 1))
    simpa [dDq] using H.const_add (jQ s)
  have AA:Tendsto (fun k=>jLo s+e k*dDa (D k)) atTop (𝓝 (jLo s)):=by
    have H:=et.mul (hv (.inr 0))
    simpa [dDa] using H.const_add (jLo s)
  have W:∀ᶠ k in atTop,∀ i:Fin 3,e k*dLam (D k) i≤1:=
    eventually_all.mpr fun i=>(L i).eventually_lt_const (show (0:ℝ)<1 by norm_num)|>.mono fun _ h=>h.le
  have shape:∀ᶠ k in atTop,(StageLip (A k) ∧ StageLip (B k) ∧ StageLip (C k)) ∧
      ∀ t,0≤t→0≤A k t ∧ 0≤B k t ∧ 0≤C k t:=by
    filter_upwards [h,ep,W,Q.eventually_const_lt q0,Q.eventually_lt_const q1,AA.eventually_const_lt a0] with k hk ek wk ql qh ah
    exact compact_stage_shape (D k) s (e k) K hk ek.le wk ⟨ql.le,qh.le⟩ ah.le
  have J:=centeredJet_const e 0
  have JA:=moving_stageA_jet D d0 K e (fun _=>shoulderStar) (fun _=>0) (fun _=>0) shoulderStar 0 0
    h hd hv tendsto_const_nhds J ep et (by intro;exact Eventually.of_forall (fun _=>rfl))
  have JB:=moving_stageB_jet D d0 K e (fun _=>shoulderStar) (fun _=>0) (fun _=>0) shoulderStar 0 0
    h hd hv tendsto_const_nhds (by linarith) J ep et (by intro hh;exfalso;linarith) (by intro hh;exfalso;unfold movingHi at hh;linarith)
  have JC:=moving_stageC_jet D d0 K e (fun _=>0) (fun _=>0) 0 0
    h hd hv J ep et (by norm_num)
  have LA:Tendsto (fun k=>A k 0) atTop (𝓝 (movingA shoulderStar 0)):=by
    refine (JA.actual ep et).congr' (Eventually.of_forall fun k=>?_ )
    rw [(fixed_moving_compact_eq (D k) (e k)).1]
  have LB:Tendsto (fun k=>B k 0) atTop (𝓝 (movingB shoulderStar 0)):=by
    refine (JB.actual ep et).congr' (Eventually.of_forall fun k=>?_ )
    rw [(fixed_moving_compact_eq (D k) (e k)).2]
  have LC:Tendsto (fun k=>C k 0) atTop (𝓝 (baseC 0)):=JC.actual ep et
  have am:movingA shoulderStar 0<3/2:=by unfold movingA;norm_num;linarith
  have bm:movingB shoulderStar 0<3/2:=by
    unfold movingB
    rw [max_eq_left (show 0≤shoulderStar by linarith),max_eq_left (show 0≤movingHi shoulderStar by unfold movingHi;linarith),moving_middle_mean shoulderStar au]
    linarith
  have cm:baseC 0<3/2:=by norm_num [baseC]
  have Dm:∀ᶠ k in atTop,E k 0≤3/2:=by
    filter_upwards [gp,et.eventually_lt_const (show (0:ℝ)<3/2 by norm_num)] with k hg he
    change jointStageD (g k) (e k) 0≤3/2
    simpa [jointStageD,hg.2.1] using he.le
  have Dn:∀ᶠ k in atTop,∀ t,0≤t→0≤E k t:=by
    filter_upwards [gp,ep] with k hg ek t ht
    unfold E jointStageD
    exact add_nonneg ht (mul_nonneg ek.le (hg.2.2.2.1 t ht))
  filter_upwards [shape,LA.eventually_lt_const am,LB.eventually_lt_const bm,LC.eventually_lt_const cm,Dm,Dn,dlip] with k sh la lb lc dm dn dl j
  exact ⟨bounded_mean_panel _ _ _ sh.1.2.1 sh.1.2.2 dl (fun t ht=>(sh.2 t ht).2.1) (fun t ht=>(sh.2 t ht).2.2) dn lb.le lc.le dm j,
    bounded_mean_panel _ _ _ sh.1.1 sh.1.2.2 dl (fun t ht=>(sh.2 t ht).1) (fun t ht=>(sh.2 t ht).2.2) dn la.le lc.le dm j,
    bounded_mean_panel _ _ _ sh.1.1 sh.1.2.1 dl (fun t ht=>(sh.2 t ht).1) (fun t ht=>(sh.2 t ht).2.1) dn la.le lb.le dm j⟩

#print axioms fixed_compact_panel_eventual
end
end OrderValue
