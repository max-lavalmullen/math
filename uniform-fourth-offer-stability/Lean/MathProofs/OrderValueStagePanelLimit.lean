import MathProofs.OrderValueUniformStageValidity
import Mathlib.Tactic.FinCases
namespace OrderValue
open Set Filter Topology
noncomputable section

theorem stage_tendsto_comp (F:ℝ→ℝ→ℝ)(f:ℝ→ℝ)(x y:ℝ)
    (lip:∀ᶠ e in 𝓝[>] (0:ℝ),StageLip (F e))
    (hf:Tendsto f (𝓝[>] (0:ℝ)) (𝓝 x))
    (hF:Tendsto (fun e=>F e x) (𝓝[>] (0:ℝ)) (𝓝 y)):
    Tendsto (fun e=>F e (f e)) (𝓝[>] (0:ℝ)) (𝓝 y):=by
  apply Metric.tendsto_nhds.mpr
  intro δ hd
  filter_upwards [Metric.tendsto_nhds.mp hf (δ/2) (by positivity),
    Metric.tendsto_nhds.mp hF (δ/2) (by positivity),lip] with e h h' hl
  have K:=hl (f e) x
  rw [Real.dist_eq] at h h' ⊢
  calc
    |F e (f e)-y|=|(F e (f e)-F e x)+(F e x-y)|:=by congr 1;ring
    _≤|F e (f e)-F e x|+|F e x-y|:=abs_add_le _ _
    _<δ:=by linarith only [K,h,h']

theorem stage_avg_limit {f g:ℝ→ℝ}{x y:ℝ}
    (hf:Tendsto f (𝓝[>] (0:ℝ)) (𝓝 x))(hg:Tendsto g (𝓝[>] (0:ℝ)) (𝓝 y)):
    Tendsto (fun e=>(f e+g e)/2) (𝓝[>] (0:ℝ)) (𝓝 ((x+y)/2)):=
  (hf.add hg).div_const 2

theorem stage_panel_limit (A B C:ℝ→ℝ→ℝ)(F0 F1 F2:ℝ→ℝ)
    (lA:∀ᶠ e in 𝓝[>] (0:ℝ),StageLip (A e))
    (lB:∀ᶠ e in 𝓝[>] (0:ℝ),StageLip (B e))
    (lC:∀ᶠ e in 𝓝[>] (0:ℝ),StageLip (C e))
    (A0:∀ t,0≤t→Tendsto (fun e=>A e t) (𝓝[>] (0:ℝ)) (𝓝 (F0 t)))
    (B0:∀ t,0≤t→Tendsto (fun e=>B e t) (𝓝[>] (0:ℝ)) (𝓝 (F1 t)))
    (C0:∀ t,0≤t→Tendsto (fun e=>C e t) (𝓝[>] (0:ℝ)) (𝓝 (F2 t)))
    (n0:∀ t,0≤t→0<F0 t)(n1:∀ t,0≤t→0<F1 t)(n2:∀ t,0≤t→0<F2 t):
    (∀ i,0<fourPanel F0 F1 F2 i) ∧
    (∀ i,Tendsto (fun e=>fourPanel (A e) (B e) (C e) i) (𝓝[>] (0:ℝ)) (𝓝 (fourPanel F0 F1 F2 i))):=by
  have N0:0<F0 ((0:ℝ)):=n0 _ (show (0:ℝ)≤0 by norm_num)
  have J0:Tendsto (fun e=>A e ((0:ℝ))) (𝓝[>] (0:ℝ)) (𝓝 (F0 ((0:ℝ)))):=stage_tendsto_comp A _ _ _ lA tendsto_const_nhds (A0 _ (show (0:ℝ)≤0 by norm_num))
  have N1:0<F1 ((0:ℝ)):=n1 _ (show (0:ℝ)≤0 by norm_num)
  have J1:Tendsto (fun e=>B e ((0:ℝ))) (𝓝[>] (0:ℝ)) (𝓝 (F1 ((0:ℝ)))):=stage_tendsto_comp B _ _ _ lB tendsto_const_nhds (B0 _ (show (0:ℝ)≤0 by norm_num))
  have N2:0<F2 ((0:ℝ)):=n2 _ (show (0:ℝ)≤0 by norm_num)
  have J2:Tendsto (fun e=>C e ((0:ℝ))) (𝓝[>] (0:ℝ)) (𝓝 (F2 ((0:ℝ)))):=stage_tendsto_comp C _ _ _ lC tendsto_const_nhds (C0 _ (show (0:ℝ)≤0 by norm_num))
  have N3:0<F0 (F1 ((0:ℝ))):=n0 _ N1.le
  have J3:Tendsto (fun e=>A e (B e ((0:ℝ)))) (𝓝[>] (0:ℝ)) (𝓝 (F0 (F1 ((0:ℝ))))):=stage_tendsto_comp A _ _ _ lA J1 (A0 _ N1.le)
  have N4:0<F0 (F2 ((0:ℝ))):=n0 _ N2.le
  have J4:Tendsto (fun e=>A e (C e ((0:ℝ)))) (𝓝[>] (0:ℝ)) (𝓝 (F0 (F2 ((0:ℝ))))):=stage_tendsto_comp A _ _ _ lA J2 (A0 _ N2.le)
  have N5:0<F1 (F0 ((0:ℝ))):=n1 _ N0.le
  have J5:Tendsto (fun e=>B e (A e ((0:ℝ)))) (𝓝[>] (0:ℝ)) (𝓝 (F1 (F0 ((0:ℝ))))):=stage_tendsto_comp B _ _ _ lB J0 (B0 _ N0.le)
  have N6:0<F1 (F2 ((0:ℝ))):=n1 _ N2.le
  have J6:Tendsto (fun e=>B e (C e ((0:ℝ)))) (𝓝[>] (0:ℝ)) (𝓝 (F1 (F2 ((0:ℝ))))):=stage_tendsto_comp B _ _ _ lB J2 (B0 _ N2.le)
  have N7:0<F2 (F0 ((0:ℝ))):=n2 _ N0.le
  have J7:Tendsto (fun e=>C e (A e ((0:ℝ)))) (𝓝[>] (0:ℝ)) (𝓝 (F2 (F0 ((0:ℝ))))):=stage_tendsto_comp C _ _ _ lC J0 (C0 _ N0.le)
  have N8:0<F2 (F1 ((0:ℝ))):=n2 _ N1.le
  have J8:Tendsto (fun e=>C e (B e ((0:ℝ)))) (𝓝[>] (0:ℝ)) (𝓝 (F2 (F1 ((0:ℝ))))):=stage_tendsto_comp C _ _ _ lC J1 (C0 _ N1.le)
  have N9:0<((F0 (F1 ((0:ℝ))))+(F1 (F0 ((0:ℝ)))))/2:=by linarith only [N3,N5]
  have J9:Tendsto (fun e=>((A e (B e ((0:ℝ))))+(B e (A e ((0:ℝ)))))/2) (𝓝[>] (0:ℝ)) (𝓝 (((F0 (F1 ((0:ℝ))))+(F1 (F0 ((0:ℝ)))))/2)):=(J3.add J5).div_const 2
  have N10:0<((F0 (F2 ((0:ℝ))))+(F2 (F0 ((0:ℝ)))))/2:=by linarith only [N4,N7]
  have J10:Tendsto (fun e=>((A e (C e ((0:ℝ))))+(C e (A e ((0:ℝ)))))/2) (𝓝[>] (0:ℝ)) (𝓝 (((F0 (F2 ((0:ℝ))))+(F2 (F0 ((0:ℝ)))))/2)):=(J4.add J7).div_const 2
  have N11:0<((F1 (F2 ((0:ℝ))))+(F2 (F1 ((0:ℝ)))))/2:=by linarith only [N6,N8]
  have J11:Tendsto (fun e=>((B e (C e ((0:ℝ))))+(C e (B e ((0:ℝ)))))/2) (𝓝[>] (0:ℝ)) (𝓝 (((F1 (F2 ((0:ℝ))))+(F2 (F1 ((0:ℝ)))))/2)):=(J6.add J8).div_const 2
  have N12:0<F0 (F1 (F2 ((0:ℝ)))):=n0 _ N6.le
  have J12:Tendsto (fun e=>A e (B e (C e ((0:ℝ))))) (𝓝[>] (0:ℝ)) (𝓝 (F0 (F1 (F2 ((0:ℝ)))))):=stage_tendsto_comp A _ _ _ lA J6 (A0 _ N6.le)
  have N13:0<F0 (F2 (F1 ((0:ℝ)))):=n0 _ N8.le
  have J13:Tendsto (fun e=>A e (C e (B e ((0:ℝ))))) (𝓝[>] (0:ℝ)) (𝓝 (F0 (F2 (F1 ((0:ℝ)))))):=stage_tendsto_comp A _ _ _ lA J8 (A0 _ N8.le)
  have N14:0<F1 (F0 (F2 ((0:ℝ)))):=n1 _ N4.le
  have J14:Tendsto (fun e=>B e (A e (C e ((0:ℝ))))) (𝓝[>] (0:ℝ)) (𝓝 (F1 (F0 (F2 ((0:ℝ)))))):=stage_tendsto_comp B _ _ _ lB J4 (B0 _ N4.le)
  have N15:0<F1 (F2 (F0 ((0:ℝ)))):=n1 _ N7.le
  have J15:Tendsto (fun e=>B e (C e (A e ((0:ℝ))))) (𝓝[>] (0:ℝ)) (𝓝 (F1 (F2 (F0 ((0:ℝ)))))):=stage_tendsto_comp B _ _ _ lB J7 (B0 _ N7.le)
  have N16:0<F2 (F0 (F1 ((0:ℝ)))):=n2 _ N3.le
  have J16:Tendsto (fun e=>C e (A e (B e ((0:ℝ))))) (𝓝[>] (0:ℝ)) (𝓝 (F2 (F0 (F1 ((0:ℝ)))))):=stage_tendsto_comp C _ _ _ lC J3 (C0 _ N3.le)
  have N17:0<F2 (F1 (F0 ((0:ℝ)))):=n2 _ N5.le
  have J17:Tendsto (fun e=>C e (B e (A e ((0:ℝ))))) (𝓝[>] (0:ℝ)) (𝓝 (F2 (F1 (F0 ((0:ℝ)))))):=stage_tendsto_comp C _ _ _ lC J5 (C0 _ N5.le)
  have N19:0<F0 (((F1 (F2 ((0:ℝ))))+(F2 (F1 ((0:ℝ)))))/2):=n0 _ N11.le
  have J19:Tendsto (fun e=>A e (((B e (C e ((0:ℝ))))+(C e (B e ((0:ℝ)))))/2)) (𝓝[>] (0:ℝ)) (𝓝 (F0 (((F1 (F2 ((0:ℝ))))+(F2 (F1 ((0:ℝ)))))/2))):=stage_tendsto_comp A _ _ _ lA J11 (A0 _ N11.le)
  have N21:0<((F2 (F0 ((0:ℝ))))+(F0 (F2 ((0:ℝ)))))/2:=by linarith only [N7,N4]
  have J21:Tendsto (fun e=>((C e (A e ((0:ℝ))))+(A e (C e ((0:ℝ)))))/2) (𝓝[>] (0:ℝ)) (𝓝 (((F2 (F0 ((0:ℝ))))+(F0 (F2 ((0:ℝ)))))/2)):=(J7.add J4).div_const 2
  have N20:0<F1 (((F2 (F0 ((0:ℝ))))+(F0 (F2 ((0:ℝ)))))/2):=n1 _ N21.le
  have J20:Tendsto (fun e=>B e (((C e (A e ((0:ℝ))))+(A e (C e ((0:ℝ)))))/2)) (𝓝[>] (0:ℝ)) (𝓝 (F1 (((F2 (F0 ((0:ℝ))))+(F0 (F2 ((0:ℝ)))))/2))):=stage_tendsto_comp B _ _ _ lB J21 (B0 _ N21.le)
  have N22:0<F2 (((F0 (F1 ((0:ℝ))))+(F1 (F0 ((0:ℝ)))))/2):=n2 _ N9.le
  have J22:Tendsto (fun e=>C e (((A e (B e ((0:ℝ))))+(B e (A e ((0:ℝ)))))/2)) (𝓝[>] (0:ℝ)) (𝓝 (F2 (((F0 (F1 ((0:ℝ))))+(F1 (F0 ((0:ℝ)))))/2))):=stage_tendsto_comp C _ _ _ lC J9 (C0 _ N9.le)
  have N18:0<((F0 (((F1 (F2 ((0:ℝ))))+(F2 (F1 ((0:ℝ)))))/2))+(F1 (((F2 (F0 ((0:ℝ))))+(F0 (F2 ((0:ℝ)))))/2))+(F2 (((F0 (F1 ((0:ℝ))))+(F1 (F0 ((0:ℝ)))))/2)))/3:=by linarith only [N19,N20,N22]
  have J18:Tendsto (fun e=>((A e (((B e (C e ((0:ℝ))))+(C e (B e ((0:ℝ)))))/2))+(B e (((C e (A e ((0:ℝ))))+(A e (C e ((0:ℝ)))))/2))+(C e (((A e (B e ((0:ℝ))))+(B e (A e ((0:ℝ)))))/2)))/3) (𝓝[>] (0:ℝ)) (𝓝 (((F0 (((F1 (F2 ((0:ℝ))))+(F2 (F1 ((0:ℝ)))))/2))+(F1 (((F2 (F0 ((0:ℝ))))+(F0 (F2 ((0:ℝ)))))/2))+(F2 (((F0 (F1 ((0:ℝ))))+(F1 (F0 ((0:ℝ)))))/2)))/3)):=((J19.add J20).add J22).div_const 3
  constructor
  · intro i; fin_cases i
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
  · intro i; fin_cases i
    · exact J0
    · exact J1
    · exact J2
    · exact J3
    · exact J4
    · exact J5
    · exact J6
    · exact J7
    · exact J8
    · exact J9
    · exact J10
    · exact J11
    · exact J12
    · exact J13
    · exact J14
    · exact J15
    · exact J16
    · exact J17
    · exact J18
#print axioms stage_tendsto_comp
#print axioms stage_panel_limit
end
end OrderValue
