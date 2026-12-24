import MathProofs.OrderValueLowShiftJetActual
import Mathlib.Tactic.FinCases
namespace OrderValue
open Set Filter Topology
noncomputable section

theorem four_panel_nonneg (F0 F1 F2:ℝ→ℝ)
    (n0:∀ t,0≤t→0≤F0 t)(n1:∀ t,0≤t→0≤F1 t)(n2:∀ t,0≤t→0≤F2 t):
    ∀ i,0≤fourPanel F0 F1 F2 i:=by
  have N0:0≤F0 ((0:ℝ)):=n0 _ (by norm_num : (0:ℝ)≤0)
  have N1:0≤F1 ((0:ℝ)):=n1 _ (by norm_num : (0:ℝ)≤0)
  have N2:0≤F2 ((0:ℝ)):=n2 _ (by norm_num : (0:ℝ)≤0)
  have N3:0≤F0 (F1 ((0:ℝ))):=n0 _ N1
  have N4:0≤F0 (F2 ((0:ℝ))):=n0 _ N2
  have N5:0≤F1 (F0 ((0:ℝ))):=n1 _ N0
  have N6:0≤F1 (F2 ((0:ℝ))):=n1 _ N2
  have N7:0≤F2 (F0 ((0:ℝ))):=n2 _ N0
  have N8:0≤F2 (F1 ((0:ℝ))):=n2 _ N1
  have N9:0≤((F0 (F1 ((0:ℝ))))+(F1 (F0 ((0:ℝ)))))/2:=by linarith only [N3,N5]
  have N10:0≤((F0 (F2 ((0:ℝ))))+(F2 (F0 ((0:ℝ)))))/2:=by linarith only [N4,N7]
  have N11:0≤((F1 (F2 ((0:ℝ))))+(F2 (F1 ((0:ℝ)))))/2:=by linarith only [N6,N8]
  have N12:0≤F0 (F1 (F2 ((0:ℝ)))):=n0 _ N6
  have N13:0≤F0 (F2 (F1 ((0:ℝ)))):=n0 _ N8
  have N14:0≤F1 (F0 (F2 ((0:ℝ)))):=n1 _ N4
  have N15:0≤F1 (F2 (F0 ((0:ℝ)))):=n1 _ N7
  have N16:0≤F2 (F0 (F1 ((0:ℝ)))):=n2 _ N3
  have N17:0≤F2 (F1 (F0 ((0:ℝ)))):=n2 _ N5
  have N19:0≤F0 (((F1 (F2 ((0:ℝ))))+(F2 (F1 ((0:ℝ)))))/2):=n0 _ N11
  have N21:0≤((F2 (F0 ((0:ℝ))))+(F0 (F2 ((0:ℝ)))))/2:=by linarith only [N7,N4]
  have N20:0≤F1 (((F2 (F0 ((0:ℝ))))+(F0 (F2 ((0:ℝ)))))/2):=n1 _ N21
  have N22:0≤F2 (((F0 (F1 ((0:ℝ))))+(F1 (F0 ((0:ℝ)))))/2):=n2 _ N9
  have N18:0≤((F0 (((F1 (F2 ((0:ℝ))))+(F2 (F1 ((0:ℝ)))))/2))+(F1 (((F2 (F0 ((0:ℝ))))+(F0 (F2 ((0:ℝ)))))/2))+(F2 (((F0 (F1 ((0:ℝ))))+(F1 (F0 ((0:ℝ)))))/2)))/3:=by linarith only [N19,N20,N22]
  intro i
  fin_cases i
  · exact N0
  · exact N1
  · exact N2
  · exact N3
  · exact N4
  · exact N5
  · exact N6
  · exact N7
  · exact N8
  · exact N9
  · exact N10
  · exact N11
  · exact N12
  · exact N13
  · exact N14
  · exact N15
  · exact N16
  · exact N17
  · exact N18

theorem low_shift_zero_rate (s da e t:ℝ)(p U:ℝ→ℝ)(lam:ℝ)(ep:0<e)(tp:0≤t):
    lowShiftMixA s da p (fun u=>max 0 u) U lam e t=rateMixA s da p U lam e t:=by
  unfold lowShiftMixA rateMixA mixStage lowShiftStage rareRateStage
  by_cases h:p e=0
  · simp [h]
  · have K:spreadStage 0 (fun u=>max 0 u) e t=t:=by
      unfold spreadStage
      rw [if_neg (ne_of_gt ep),sub_zero]
      dsimp only
      rw [max_eq_right (div_nonneg tp ep.le),zero_add]
      field_simp
    rw [if_neg h,if_neg h,K]

theorem spread_max_actual (x d e t:ℝ)(ep:0<e):
    spreadStage x (fun u=>max d u) e t=max (x+e*d) t:=by
  unfold spreadStage
  rw [if_neg (ne_of_gt ep)]
  dsimp only
  by_cases h:d≤(t-x)/e
  · rw [max_eq_right h,max_eq_right (by have H: d*e≤t-x:=(le_div_iff₀ ep).mp h;nlinarith only [H])]
    field_simp
    <;> ring
  · have h':(t-x)/e≤d:=le_of_not_ge h
    rw [max_eq_left h',max_eq_left (by have H:t-x≤d*e:=(div_le_iff₀ ep).mp h';nlinarith only [H])]


theorem fourth_uniform_low_shift_sharp_witness:
    let s:=Real.sqrt (102:ℝ)
    let a:=jLo s
    let da:ℝ:= -a/2
    let dl:ℝ:=(1-a)/2
    let dc:ℝ:= -a/4
    let dq:ℝ:=0
    let g:=fun t:ℝ=>max (1-t/(a/2)) 0
    let H:=fun e=>h4F (lowShiftMixA s da (fun e=>e^2) (fun u=>max 0 u) (fun _=>0) 0 e) (spreadMixB s dq (fun t=>max dl t) (fun t=>max dc t) (fun _=>0) 0 e) (spreadMixC (fun t=>max 0 t) (fun _=>0) 0 e) (jointStageD g e)
    let R:=fun e=>r4F (lowShiftMixA s da (fun e=>e^2) (fun u=>max 0 u) (fun _=>0) 0 e) (spreadMixB s dq (fun t=>max dl t) (fun t=>max dc t) (fun _=>0) 0 e) (spreadMixC (fun t=>max 0 t) (fun _=>0) 0 e) (jointStageD g e)
    Tendsto (fun e=>(H e/R e-jointRho)/e) (𝓝[>] (0:ℝ)) (𝓝 (jointMargin/jointR0)):=by
  dsimp only
  apply fourth_rate_spread_ratio_sharp_witness.congr'
  filter_upwards [self_mem_nhdsWithin] with e he
  have ep:0<e:=he
  let s:=Real.sqrt (102:ℝ)
  let a:=jLo s
  let da:ℝ:= -a/2
  let dl:ℝ:=(1-a)/2
  let dc:ℝ:= -a/4
  let g:=fun t:ℝ=>max (1-t/(a/2)) 0
  let B:=spreadMixB s 0 (fun t=>max dl t) (fun t=>max dc t) (fun _=>0) 0 e
  let C:=spreadMixC (fun t=>max 0 t) (fun _=>0) 0 e
  let D:=jointStageD g e
  let A:=rateMixA s da (fun e=>e^2) (fun _=>0) 0 e
  let A':=lowShiftMixA s da (fun e=>e^2) (fun u=>max 0 u) (fun _=>0) 0 e
  have hr:s^2=102:=Real.sq_sqrt (by norm_num)
  have ss:0≤s:=Real.sqrt_nonneg _
  have sl:10<s:=by by_contra! h;nlinarith only [hr,h,ss,mul_nonneg ss (show 0≤10-s by linarith)]
  have su:s<11:=by by_contra! h;nlinarith only [hr,h,ss,mul_nonneg ss (show 0≤s-11 by linarith)]
  have q0:0≤jQ s:=by unfold jQ;linarith
  have q1:jQ s≤1:=by unfold jQ;linarith
  have nB:∀ t,0≤t→0≤B t:=by
    intro t ht
    dsimp [B,spreadMixB,mixStage,spreadStageB]
    simp only [zero_mul,add_zero,zero_add,mul_zero]
    rw [spread_max_actual _ _ _ _ ep,spread_max_actual _ _ _ _ ep]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr q1) (ht.trans (le_max_right _ _))) (mul_nonneg q0 (ht.trans (le_max_right _ _)))
  have nC:∀ t,0≤t→0≤C t:=by
    intro t ht
    dsimp [C,spreadMixC,mixStage]
    simp only [zero_mul,add_zero,zero_add,mul_zero]
    rw [spread_max_actual _ _ _ _ ep]
    exact ht.trans (le_max_right _ _)
  have nD:∀ t,0≤t→0≤D t:=by
    intro t ht
    exact add_nonneg ht (mul_nonneg ep.le (le_max_right _ _))
  have eq:∀ t,0≤t→A' t=A t:=fun t ht=>low_shift_zero_rate s da e t _ _ 0 ep ht
  obtain ⟨H,R⟩:=four_panel_matches A B C D A' B C D (eq 0 (by norm_num)) rfl rfl rfl
    (fun i=>eq _ (four_panel_nonneg B C D nB nC nD i)) (fun _=>rfl) (fun _=>rfl) (fun _=>rfl)
  change (h4F A B C D/r4F A B C D-jointRho)/e=(h4F A' B C D/r4F A' B C D-jointRho)/e
  rw [H,R]
#print axioms four_panel_nonneg
#print axioms low_shift_zero_rate
#print axioms fourth_uniform_low_shift_sharp_witness
end
end OrderValue
