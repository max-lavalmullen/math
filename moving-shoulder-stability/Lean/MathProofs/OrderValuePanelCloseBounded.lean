import MathProofs.OrderValueFourOfferCompression
import Mathlib.Tactic.FinCases
namespace OrderValue
noncomputable section
set_option maxHeartbeats 6000000
/-- Uniform proximity of every hidden or announced continuation cutoff,
computed from local stage errors on the bounded base interval. -/
theorem four_panel_close_bounded (F0 F1 F2 G0 G1 G2:ℝ→ℝ)(m0 m1 m2 d0 d1 d2 K:ℝ)
    (m0p:0≤m0)(m1p:0≤m1)(m2p:0≤m2)(d0p:0≤d0)(d1p:0≤d1)(d2p:0≤d2)(Kp:m0+m1+m2≤K)

    (F0b:∀ t:ℝ,0≤t→0≤F0 t ∧ F0 t≤t+m0)
    (l0:∀ x y,|G0 x-G0 y|≤|x-y|)(e0:∀ t:ℝ,0≤t→t≤K→|G0 t-F0 t|≤d0)
    (F1b:∀ t:ℝ,0≤t→0≤F1 t ∧ F1 t≤t+m1)
    (l1:∀ x y,|G1 x-G1 y|≤|x-y|)(e1:∀ t:ℝ,0≤t→t≤K→|G1 t-F1 t|≤d1)
    (F2b:∀ t:ℝ,0≤t→0≤F2 t ∧ F2 t≤t+m2)
    (l2:∀ x y,|G2 x-G2 y|≤|x-y|)(e2:∀ t:ℝ,0≤t→t≤K→|G2 t-F2 t|≤d2)
    : ∀ i:Fin 19, (0≤fourPanel F0 F1 F2 i ∧ fourPanel F0 F1 F2 i≤K) ∧
        |fourPanel G0 G1 G2 i-fourPanel F0 F1 F2 i|≤d0+d1+d2:=by
  have J1: (0≤(0:ℝ) ∧ (0:ℝ)≤0) ∧ |(0:ℝ)-0|≤0:=by norm_num
  have PJ0:|G0 ((0:ℝ))-F0 ((0:ℝ))|≤d0:=e0 _ J1.1.1 (by linarith only [J1.1.2,Kp,m0p,m1p,m2p])
  have J0:(0≤F0 ((0:ℝ)) ∧ F0 ((0:ℝ))≤m0) ∧ |G0 ((0:ℝ))-F0 ((0:ℝ))|≤d0:=by
    have B:=F0b _ J1.1.1
    refine ⟨⟨B.1,by linarith only [B.2,J1.1.2]⟩,?_⟩
    have T:=abs_sub_le (G0 ((0:ℝ))) (G0 ((0:ℝ))) (F0 ((0:ℝ)))
    have L:=l0 ((0:ℝ)) ((0:ℝ))
    linarith only [T,L,J1.2,PJ0]
  have PJ2:|G1 ((0:ℝ))-F1 ((0:ℝ))|≤d1:=e1 _ J1.1.1 (by linarith only [J1.1.2,Kp,m0p,m1p,m2p])
  have J2:(0≤F1 ((0:ℝ)) ∧ F1 ((0:ℝ))≤m1) ∧ |G1 ((0:ℝ))-F1 ((0:ℝ))|≤d1:=by
    have B:=F1b _ J1.1.1
    refine ⟨⟨B.1,by linarith only [B.2,J1.1.2]⟩,?_⟩
    have T:=abs_sub_le (G1 ((0:ℝ))) (G1 ((0:ℝ))) (F1 ((0:ℝ)))
    have L:=l1 ((0:ℝ)) ((0:ℝ))
    linarith only [T,L,J1.2,PJ2]
  have PJ3:|G2 ((0:ℝ))-F2 ((0:ℝ))|≤d2:=e2 _ J1.1.1 (by linarith only [J1.1.2,Kp,m0p,m1p,m2p])
  have J3:(0≤F2 ((0:ℝ)) ∧ F2 ((0:ℝ))≤m2) ∧ |G2 ((0:ℝ))-F2 ((0:ℝ))|≤d2:=by
    have B:=F2b _ J1.1.1
    refine ⟨⟨B.1,by linarith only [B.2,J1.1.2]⟩,?_⟩
    have T:=abs_sub_le (G2 ((0:ℝ))) (G2 ((0:ℝ))) (F2 ((0:ℝ)))
    have L:=l2 ((0:ℝ)) ((0:ℝ))
    linarith only [T,L,J1.2,PJ3]
  have PJ4:|G0 (F1 ((0:ℝ)))-F0 (F1 ((0:ℝ)))|≤d0:=e0 _ J2.1.1 (by linarith only [J2.1.2,Kp,m0p,m1p,m2p])
  have J4:(0≤F0 (F1 ((0:ℝ))) ∧ F0 (F1 ((0:ℝ)))≤m0+m1) ∧ |G0 (G1 ((0:ℝ)))-F0 (F1 ((0:ℝ)))|≤d0+d1:=by
    have B:=F0b _ J2.1.1
    refine ⟨⟨B.1,by linarith only [B.2,J2.1.2]⟩,?_⟩
    have T:=abs_sub_le (G0 (G1 ((0:ℝ)))) (G0 (F1 ((0:ℝ)))) (F0 (F1 ((0:ℝ))))
    have L:=l0 (G1 ((0:ℝ))) (F1 ((0:ℝ)))
    linarith only [T,L,J2.2,PJ4]
  have PJ5:|G0 (F2 ((0:ℝ)))-F0 (F2 ((0:ℝ)))|≤d0:=e0 _ J3.1.1 (by linarith only [J3.1.2,Kp,m0p,m1p,m2p])
  have J5:(0≤F0 (F2 ((0:ℝ))) ∧ F0 (F2 ((0:ℝ)))≤m0+m2) ∧ |G0 (G2 ((0:ℝ)))-F0 (F2 ((0:ℝ)))|≤d0+d2:=by
    have B:=F0b _ J3.1.1
    refine ⟨⟨B.1,by linarith only [B.2,J3.1.2]⟩,?_⟩
    have T:=abs_sub_le (G0 (G2 ((0:ℝ)))) (G0 (F2 ((0:ℝ)))) (F0 (F2 ((0:ℝ))))
    have L:=l0 (G2 ((0:ℝ))) (F2 ((0:ℝ)))
    linarith only [T,L,J3.2,PJ5]
  have PJ6:|G1 (F0 ((0:ℝ)))-F1 (F0 ((0:ℝ)))|≤d1:=e1 _ J0.1.1 (by linarith only [J0.1.2,Kp,m0p,m1p,m2p])
  have J6:(0≤F1 (F0 ((0:ℝ))) ∧ F1 (F0 ((0:ℝ)))≤m0+m1) ∧ |G1 (G0 ((0:ℝ)))-F1 (F0 ((0:ℝ)))|≤d0+d1:=by
    have B:=F1b _ J0.1.1
    refine ⟨⟨B.1,by linarith only [B.2,J0.1.2]⟩,?_⟩
    have T:=abs_sub_le (G1 (G0 ((0:ℝ)))) (G1 (F0 ((0:ℝ)))) (F1 (F0 ((0:ℝ))))
    have L:=l1 (G0 ((0:ℝ))) (F0 ((0:ℝ)))
    linarith only [T,L,J0.2,PJ6]
  have PJ7:|G1 (F2 ((0:ℝ)))-F1 (F2 ((0:ℝ)))|≤d1:=e1 _ J3.1.1 (by linarith only [J3.1.2,Kp,m0p,m1p,m2p])
  have J7:(0≤F1 (F2 ((0:ℝ))) ∧ F1 (F2 ((0:ℝ)))≤m1+m2) ∧ |G1 (G2 ((0:ℝ)))-F1 (F2 ((0:ℝ)))|≤d1+d2:=by
    have B:=F1b _ J3.1.1
    refine ⟨⟨B.1,by linarith only [B.2,J3.1.2]⟩,?_⟩
    have T:=abs_sub_le (G1 (G2 ((0:ℝ)))) (G1 (F2 ((0:ℝ)))) (F1 (F2 ((0:ℝ))))
    have L:=l1 (G2 ((0:ℝ))) (F2 ((0:ℝ)))
    linarith only [T,L,J3.2,PJ7]
  have PJ8:|G2 (F0 ((0:ℝ)))-F2 (F0 ((0:ℝ)))|≤d2:=e2 _ J0.1.1 (by linarith only [J0.1.2,Kp,m0p,m1p,m2p])
  have J8:(0≤F2 (F0 ((0:ℝ))) ∧ F2 (F0 ((0:ℝ)))≤m0+m2) ∧ |G2 (G0 ((0:ℝ)))-F2 (F0 ((0:ℝ)))|≤d0+d2:=by
    have B:=F2b _ J0.1.1
    refine ⟨⟨B.1,by linarith only [B.2,J0.1.2]⟩,?_⟩
    have T:=abs_sub_le (G2 (G0 ((0:ℝ)))) (G2 (F0 ((0:ℝ)))) (F2 (F0 ((0:ℝ))))
    have L:=l2 (G0 ((0:ℝ))) (F0 ((0:ℝ)))
    linarith only [T,L,J0.2,PJ8]
  have PJ9:|G2 (F1 ((0:ℝ)))-F2 (F1 ((0:ℝ)))|≤d2:=e2 _ J2.1.1 (by linarith only [J2.1.2,Kp,m0p,m1p,m2p])
  have J9:(0≤F2 (F1 ((0:ℝ))) ∧ F2 (F1 ((0:ℝ)))≤m1+m2) ∧ |G2 (G1 ((0:ℝ)))-F2 (F1 ((0:ℝ)))|≤d1+d2:=by
    have B:=F2b _ J2.1.1
    refine ⟨⟨B.1,by linarith only [B.2,J2.1.2]⟩,?_⟩
    have T:=abs_sub_le (G2 (G1 ((0:ℝ)))) (G2 (F1 ((0:ℝ)))) (F2 (F1 ((0:ℝ))))
    have L:=l2 (G1 ((0:ℝ))) (F1 ((0:ℝ)))
    linarith only [T,L,J2.2,PJ9]
  have J10:(0≤((F0 (F1 ((0:ℝ))))+(F1 (F0 ((0:ℝ)))))/2 ∧ ((F0 (F1 ((0:ℝ))))+(F1 (F0 ((0:ℝ)))))/2≤m0+m1) ∧ |(((G0 (G1 ((0:ℝ))))+(G1 (G0 ((0:ℝ)))))/2)-(((F0 (F1 ((0:ℝ))))+(F1 (F0 ((0:ℝ)))))/2)|≤d0+d1:=by
    refine ⟨⟨by linarith only [J4.1.1,J6.1.1], by linarith only [J4.1.2,J6.1.2]⟩,?_⟩
    apply abs_le.mpr
    constructor <;> linarith only [(abs_le.mp J4.2).1,(abs_le.mp J4.2).2,(abs_le.mp J6.2).1,(abs_le.mp J6.2).2]
  have J11:(0≤((F0 (F2 ((0:ℝ))))+(F2 (F0 ((0:ℝ)))))/2 ∧ ((F0 (F2 ((0:ℝ))))+(F2 (F0 ((0:ℝ)))))/2≤m0+m2) ∧ |(((G0 (G2 ((0:ℝ))))+(G2 (G0 ((0:ℝ)))))/2)-(((F0 (F2 ((0:ℝ))))+(F2 (F0 ((0:ℝ)))))/2)|≤d0+d2:=by
    refine ⟨⟨by linarith only [J5.1.1,J8.1.1], by linarith only [J5.1.2,J8.1.2]⟩,?_⟩
    apply abs_le.mpr
    constructor <;> linarith only [(abs_le.mp J5.2).1,(abs_le.mp J5.2).2,(abs_le.mp J8.2).1,(abs_le.mp J8.2).2]
  have J12:(0≤((F1 (F2 ((0:ℝ))))+(F2 (F1 ((0:ℝ)))))/2 ∧ ((F1 (F2 ((0:ℝ))))+(F2 (F1 ((0:ℝ)))))/2≤m1+m2) ∧ |(((G1 (G2 ((0:ℝ))))+(G2 (G1 ((0:ℝ)))))/2)-(((F1 (F2 ((0:ℝ))))+(F2 (F1 ((0:ℝ)))))/2)|≤d1+d2:=by
    refine ⟨⟨by linarith only [J7.1.1,J9.1.1], by linarith only [J7.1.2,J9.1.2]⟩,?_⟩
    apply abs_le.mpr
    constructor <;> linarith only [(abs_le.mp J7.2).1,(abs_le.mp J7.2).2,(abs_le.mp J9.2).1,(abs_le.mp J9.2).2]
  have PJ13:|G0 (F1 (F2 ((0:ℝ))))-F0 (F1 (F2 ((0:ℝ))))|≤d0:=e0 _ J7.1.1 (by linarith only [J7.1.2,Kp,m0p,m1p,m2p])
  have J13:(0≤F0 (F1 (F2 ((0:ℝ)))) ∧ F0 (F1 (F2 ((0:ℝ))))≤m0+m1+m2) ∧ |G0 (G1 (G2 ((0:ℝ))))-F0 (F1 (F2 ((0:ℝ))))|≤d0+d1+d2:=by
    have B:=F0b _ J7.1.1
    refine ⟨⟨B.1,by linarith only [B.2,J7.1.2]⟩,?_⟩
    have T:=abs_sub_le (G0 (G1 (G2 ((0:ℝ))))) (G0 (F1 (F2 ((0:ℝ))))) (F0 (F1 (F2 ((0:ℝ)))))
    have L:=l0 (G1 (G2 ((0:ℝ)))) (F1 (F2 ((0:ℝ))))
    linarith only [T,L,J7.2,PJ13]
  have PJ14:|G0 (F2 (F1 ((0:ℝ))))-F0 (F2 (F1 ((0:ℝ))))|≤d0:=e0 _ J9.1.1 (by linarith only [J9.1.2,Kp,m0p,m1p,m2p])
  have J14:(0≤F0 (F2 (F1 ((0:ℝ)))) ∧ F0 (F2 (F1 ((0:ℝ))))≤m0+m1+m2) ∧ |G0 (G2 (G1 ((0:ℝ))))-F0 (F2 (F1 ((0:ℝ))))|≤d0+d1+d2:=by
    have B:=F0b _ J9.1.1
    refine ⟨⟨B.1,by linarith only [B.2,J9.1.2]⟩,?_⟩
    have T:=abs_sub_le (G0 (G2 (G1 ((0:ℝ))))) (G0 (F2 (F1 ((0:ℝ))))) (F0 (F2 (F1 ((0:ℝ)))))
    have L:=l0 (G2 (G1 ((0:ℝ)))) (F2 (F1 ((0:ℝ))))
    linarith only [T,L,J9.2,PJ14]
  have PJ15:|G1 (F0 (F2 ((0:ℝ))))-F1 (F0 (F2 ((0:ℝ))))|≤d1:=e1 _ J5.1.1 (by linarith only [J5.1.2,Kp,m0p,m1p,m2p])
  have J15:(0≤F1 (F0 (F2 ((0:ℝ)))) ∧ F1 (F0 (F2 ((0:ℝ))))≤m0+m1+m2) ∧ |G1 (G0 (G2 ((0:ℝ))))-F1 (F0 (F2 ((0:ℝ))))|≤d0+d1+d2:=by
    have B:=F1b _ J5.1.1
    refine ⟨⟨B.1,by linarith only [B.2,J5.1.2]⟩,?_⟩
    have T:=abs_sub_le (G1 (G0 (G2 ((0:ℝ))))) (G1 (F0 (F2 ((0:ℝ))))) (F1 (F0 (F2 ((0:ℝ)))))
    have L:=l1 (G0 (G2 ((0:ℝ)))) (F0 (F2 ((0:ℝ))))
    linarith only [T,L,J5.2,PJ15]
  have PJ16:|G1 (F2 (F0 ((0:ℝ))))-F1 (F2 (F0 ((0:ℝ))))|≤d1:=e1 _ J8.1.1 (by linarith only [J8.1.2,Kp,m0p,m1p,m2p])
  have J16:(0≤F1 (F2 (F0 ((0:ℝ)))) ∧ F1 (F2 (F0 ((0:ℝ))))≤m0+m1+m2) ∧ |G1 (G2 (G0 ((0:ℝ))))-F1 (F2 (F0 ((0:ℝ))))|≤d0+d1+d2:=by
    have B:=F1b _ J8.1.1
    refine ⟨⟨B.1,by linarith only [B.2,J8.1.2]⟩,?_⟩
    have T:=abs_sub_le (G1 (G2 (G0 ((0:ℝ))))) (G1 (F2 (F0 ((0:ℝ))))) (F1 (F2 (F0 ((0:ℝ)))))
    have L:=l1 (G2 (G0 ((0:ℝ)))) (F2 (F0 ((0:ℝ))))
    linarith only [T,L,J8.2,PJ16]
  have PJ17:|G2 (F0 (F1 ((0:ℝ))))-F2 (F0 (F1 ((0:ℝ))))|≤d2:=e2 _ J4.1.1 (by linarith only [J4.1.2,Kp,m0p,m1p,m2p])
  have J17:(0≤F2 (F0 (F1 ((0:ℝ)))) ∧ F2 (F0 (F1 ((0:ℝ))))≤m0+m1+m2) ∧ |G2 (G0 (G1 ((0:ℝ))))-F2 (F0 (F1 ((0:ℝ))))|≤d0+d1+d2:=by
    have B:=F2b _ J4.1.1
    refine ⟨⟨B.1,by linarith only [B.2,J4.1.2]⟩,?_⟩
    have T:=abs_sub_le (G2 (G0 (G1 ((0:ℝ))))) (G2 (F0 (F1 ((0:ℝ))))) (F2 (F0 (F1 ((0:ℝ)))))
    have L:=l2 (G0 (G1 ((0:ℝ)))) (F0 (F1 ((0:ℝ))))
    linarith only [T,L,J4.2,PJ17]
  have PJ18:|G2 (F1 (F0 ((0:ℝ))))-F2 (F1 (F0 ((0:ℝ))))|≤d2:=e2 _ J6.1.1 (by linarith only [J6.1.2,Kp,m0p,m1p,m2p])
  have J18:(0≤F2 (F1 (F0 ((0:ℝ)))) ∧ F2 (F1 (F0 ((0:ℝ))))≤m0+m1+m2) ∧ |G2 (G1 (G0 ((0:ℝ))))-F2 (F1 (F0 ((0:ℝ))))|≤d0+d1+d2:=by
    have B:=F2b _ J6.1.1
    refine ⟨⟨B.1,by linarith only [B.2,J6.1.2]⟩,?_⟩
    have T:=abs_sub_le (G2 (G1 (G0 ((0:ℝ))))) (G2 (F1 (F0 ((0:ℝ))))) (F2 (F1 (F0 ((0:ℝ)))))
    have L:=l2 (G1 (G0 ((0:ℝ)))) (F1 (F0 ((0:ℝ))))
    linarith only [T,L,J6.2,PJ18]
  have PJ20:|G0 (((F1 (F2 ((0:ℝ))))+(F2 (F1 ((0:ℝ)))))/2)-F0 (((F1 (F2 ((0:ℝ))))+(F2 (F1 ((0:ℝ)))))/2)|≤d0:=e0 _ J12.1.1 (by linarith only [J12.1.2,Kp,m0p,m1p,m2p])
  have J20:(0≤F0 (((F1 (F2 ((0:ℝ))))+(F2 (F1 ((0:ℝ)))))/2) ∧ F0 (((F1 (F2 ((0:ℝ))))+(F2 (F1 ((0:ℝ)))))/2)≤m0+m1+m2) ∧ |G0 (((G1 (G2 ((0:ℝ))))+(G2 (G1 ((0:ℝ)))))/2)-F0 (((F1 (F2 ((0:ℝ))))+(F2 (F1 ((0:ℝ)))))/2)|≤d0+d1+d2:=by
    have B:=F0b _ J12.1.1
    refine ⟨⟨B.1,by linarith only [B.2,J12.1.2]⟩,?_⟩
    have T:=abs_sub_le (G0 (((G1 (G2 ((0:ℝ))))+(G2 (G1 ((0:ℝ)))))/2)) (G0 (((F1 (F2 ((0:ℝ))))+(F2 (F1 ((0:ℝ)))))/2)) (F0 (((F1 (F2 ((0:ℝ))))+(F2 (F1 ((0:ℝ)))))/2))
    have L:=l0 (((G1 (G2 ((0:ℝ))))+(G2 (G1 ((0:ℝ)))))/2) (((F1 (F2 ((0:ℝ))))+(F2 (F1 ((0:ℝ)))))/2)
    linarith only [T,L,J12.2,PJ20]
  have J22:(0≤((F2 (F0 ((0:ℝ))))+(F0 (F2 ((0:ℝ)))))/2 ∧ ((F2 (F0 ((0:ℝ))))+(F0 (F2 ((0:ℝ)))))/2≤m0+m2) ∧ |(((G2 (G0 ((0:ℝ))))+(G0 (G2 ((0:ℝ)))))/2)-(((F2 (F0 ((0:ℝ))))+(F0 (F2 ((0:ℝ)))))/2)|≤d0+d2:=by
    refine ⟨⟨by linarith only [J8.1.1,J5.1.1], by linarith only [J8.1.2,J5.1.2]⟩,?_⟩
    apply abs_le.mpr
    constructor <;> linarith only [(abs_le.mp J8.2).1,(abs_le.mp J8.2).2,(abs_le.mp J5.2).1,(abs_le.mp J5.2).2]
  have PJ21:|G1 (((F2 (F0 ((0:ℝ))))+(F0 (F2 ((0:ℝ)))))/2)-F1 (((F2 (F0 ((0:ℝ))))+(F0 (F2 ((0:ℝ)))))/2)|≤d1:=e1 _ J22.1.1 (by linarith only [J22.1.2,Kp,m0p,m1p,m2p])
  have J21:(0≤F1 (((F2 (F0 ((0:ℝ))))+(F0 (F2 ((0:ℝ)))))/2) ∧ F1 (((F2 (F0 ((0:ℝ))))+(F0 (F2 ((0:ℝ)))))/2)≤m0+m1+m2) ∧ |G1 (((G2 (G0 ((0:ℝ))))+(G0 (G2 ((0:ℝ)))))/2)-F1 (((F2 (F0 ((0:ℝ))))+(F0 (F2 ((0:ℝ)))))/2)|≤d0+d1+d2:=by
    have B:=F1b _ J22.1.1
    refine ⟨⟨B.1,by linarith only [B.2,J22.1.2]⟩,?_⟩
    have T:=abs_sub_le (G1 (((G2 (G0 ((0:ℝ))))+(G0 (G2 ((0:ℝ)))))/2)) (G1 (((F2 (F0 ((0:ℝ))))+(F0 (F2 ((0:ℝ)))))/2)) (F1 (((F2 (F0 ((0:ℝ))))+(F0 (F2 ((0:ℝ)))))/2))
    have L:=l1 (((G2 (G0 ((0:ℝ))))+(G0 (G2 ((0:ℝ)))))/2) (((F2 (F0 ((0:ℝ))))+(F0 (F2 ((0:ℝ)))))/2)
    linarith only [T,L,J22.2,PJ21]
  have PJ23:|G2 (((F0 (F1 ((0:ℝ))))+(F1 (F0 ((0:ℝ)))))/2)-F2 (((F0 (F1 ((0:ℝ))))+(F1 (F0 ((0:ℝ)))))/2)|≤d2:=e2 _ J10.1.1 (by linarith only [J10.1.2,Kp,m0p,m1p,m2p])
  have J23:(0≤F2 (((F0 (F1 ((0:ℝ))))+(F1 (F0 ((0:ℝ)))))/2) ∧ F2 (((F0 (F1 ((0:ℝ))))+(F1 (F0 ((0:ℝ)))))/2)≤m0+m1+m2) ∧ |G2 (((G0 (G1 ((0:ℝ))))+(G1 (G0 ((0:ℝ)))))/2)-F2 (((F0 (F1 ((0:ℝ))))+(F1 (F0 ((0:ℝ)))))/2)|≤d0+d1+d2:=by
    have B:=F2b _ J10.1.1
    refine ⟨⟨B.1,by linarith only [B.2,J10.1.2]⟩,?_⟩
    have T:=abs_sub_le (G2 (((G0 (G1 ((0:ℝ))))+(G1 (G0 ((0:ℝ)))))/2)) (G2 (((F0 (F1 ((0:ℝ))))+(F1 (F0 ((0:ℝ)))))/2)) (F2 (((F0 (F1 ((0:ℝ))))+(F1 (F0 ((0:ℝ)))))/2))
    have L:=l2 (((G0 (G1 ((0:ℝ))))+(G1 (G0 ((0:ℝ)))))/2) (((F0 (F1 ((0:ℝ))))+(F1 (F0 ((0:ℝ)))))/2)
    linarith only [T,L,J10.2,PJ23]
  have J19:(0≤((F0 (((F1 (F2 ((0:ℝ))))+(F2 (F1 ((0:ℝ)))))/2))+(F1 (((F2 (F0 ((0:ℝ))))+(F0 (F2 ((0:ℝ)))))/2))+(F2 (((F0 (F1 ((0:ℝ))))+(F1 (F0 ((0:ℝ)))))/2)))/3 ∧ ((F0 (((F1 (F2 ((0:ℝ))))+(F2 (F1 ((0:ℝ)))))/2))+(F1 (((F2 (F0 ((0:ℝ))))+(F0 (F2 ((0:ℝ)))))/2))+(F2 (((F0 (F1 ((0:ℝ))))+(F1 (F0 ((0:ℝ)))))/2)))/3≤m0+m1+m2) ∧ |(((G0 (((G1 (G2 ((0:ℝ))))+(G2 (G1 ((0:ℝ)))))/2))+(G1 (((G2 (G0 ((0:ℝ))))+(G0 (G2 ((0:ℝ)))))/2))+(G2 (((G0 (G1 ((0:ℝ))))+(G1 (G0 ((0:ℝ)))))/2)))/3)-(((F0 (((F1 (F2 ((0:ℝ))))+(F2 (F1 ((0:ℝ)))))/2))+(F1 (((F2 (F0 ((0:ℝ))))+(F0 (F2 ((0:ℝ)))))/2))+(F2 (((F0 (F1 ((0:ℝ))))+(F1 (F0 ((0:ℝ)))))/2)))/3)|≤d0+d1+d2:=by
    refine ⟨⟨by linarith only [J20.1.1,J21.1.1,J23.1.1], by linarith only [J20.1.2,J21.1.2,J23.1.2]⟩,?_⟩
    apply abs_le.mpr
    constructor <;> linarith only [(abs_le.mp J20.2).1,(abs_le.mp J20.2).2,(abs_le.mp J21.2).1,(abs_le.mp J21.2).2,(abs_le.mp J23.2).1,(abs_le.mp J23.2).2]
  intro i
  fin_cases i
  · change (0≤F0 ((0:ℝ)) ∧ F0 ((0:ℝ))≤K) ∧ |G0 ((0:ℝ))-F0 ((0:ℝ))|≤d0+d1+d2
    exact ⟨⟨J0.1.1,by linarith only [J0.1.2,Kp,m0p,m1p,m2p]⟩,by linarith only [J0.2,d0p,d1p,d2p]⟩
  · change (0≤F1 ((0:ℝ)) ∧ F1 ((0:ℝ))≤K) ∧ |G1 ((0:ℝ))-F1 ((0:ℝ))|≤d0+d1+d2
    exact ⟨⟨J2.1.1,by linarith only [J2.1.2,Kp,m0p,m1p,m2p]⟩,by linarith only [J2.2,d0p,d1p,d2p]⟩
  · change (0≤F2 ((0:ℝ)) ∧ F2 ((0:ℝ))≤K) ∧ |G2 ((0:ℝ))-F2 ((0:ℝ))|≤d0+d1+d2
    exact ⟨⟨J3.1.1,by linarith only [J3.1.2,Kp,m0p,m1p,m2p]⟩,by linarith only [J3.2,d0p,d1p,d2p]⟩
  · change (0≤F0 (F1 ((0:ℝ))) ∧ F0 (F1 ((0:ℝ)))≤K) ∧ |G0 (G1 ((0:ℝ)))-F0 (F1 ((0:ℝ)))|≤d0+d1+d2
    exact ⟨⟨J4.1.1,by linarith only [J4.1.2,Kp,m0p,m1p,m2p]⟩,by linarith only [J4.2,d0p,d1p,d2p]⟩
  · change (0≤F0 (F2 ((0:ℝ))) ∧ F0 (F2 ((0:ℝ)))≤K) ∧ |G0 (G2 ((0:ℝ)))-F0 (F2 ((0:ℝ)))|≤d0+d1+d2
    exact ⟨⟨J5.1.1,by linarith only [J5.1.2,Kp,m0p,m1p,m2p]⟩,by linarith only [J5.2,d0p,d1p,d2p]⟩
  · change (0≤F1 (F0 ((0:ℝ))) ∧ F1 (F0 ((0:ℝ)))≤K) ∧ |G1 (G0 ((0:ℝ)))-F1 (F0 ((0:ℝ)))|≤d0+d1+d2
    exact ⟨⟨J6.1.1,by linarith only [J6.1.2,Kp,m0p,m1p,m2p]⟩,by linarith only [J6.2,d0p,d1p,d2p]⟩
  · change (0≤F1 (F2 ((0:ℝ))) ∧ F1 (F2 ((0:ℝ)))≤K) ∧ |G1 (G2 ((0:ℝ)))-F1 (F2 ((0:ℝ)))|≤d0+d1+d2
    exact ⟨⟨J7.1.1,by linarith only [J7.1.2,Kp,m0p,m1p,m2p]⟩,by linarith only [J7.2,d0p,d1p,d2p]⟩
  · change (0≤F2 (F0 ((0:ℝ))) ∧ F2 (F0 ((0:ℝ)))≤K) ∧ |G2 (G0 ((0:ℝ)))-F2 (F0 ((0:ℝ)))|≤d0+d1+d2
    exact ⟨⟨J8.1.1,by linarith only [J8.1.2,Kp,m0p,m1p,m2p]⟩,by linarith only [J8.2,d0p,d1p,d2p]⟩
  · change (0≤F2 (F1 ((0:ℝ))) ∧ F2 (F1 ((0:ℝ)))≤K) ∧ |G2 (G1 ((0:ℝ)))-F2 (F1 ((0:ℝ)))|≤d0+d1+d2
    exact ⟨⟨J9.1.1,by linarith only [J9.1.2,Kp,m0p,m1p,m2p]⟩,by linarith only [J9.2,d0p,d1p,d2p]⟩
  · change (0≤((F0 (F1 ((0:ℝ))))+(F1 (F0 ((0:ℝ)))))/2 ∧ ((F0 (F1 ((0:ℝ))))+(F1 (F0 ((0:ℝ)))))/2≤K) ∧ |((G0 (G1 ((0:ℝ))))+(G1 (G0 ((0:ℝ)))))/2-((F0 (F1 ((0:ℝ))))+(F1 (F0 ((0:ℝ)))))/2|≤d0+d1+d2
    exact ⟨⟨J10.1.1,by linarith only [J10.1.2,Kp,m0p,m1p,m2p]⟩,by linarith only [J10.2,d0p,d1p,d2p]⟩
  · change (0≤((F0 (F2 ((0:ℝ))))+(F2 (F0 ((0:ℝ)))))/2 ∧ ((F0 (F2 ((0:ℝ))))+(F2 (F0 ((0:ℝ)))))/2≤K) ∧ |((G0 (G2 ((0:ℝ))))+(G2 (G0 ((0:ℝ)))))/2-((F0 (F2 ((0:ℝ))))+(F2 (F0 ((0:ℝ)))))/2|≤d0+d1+d2
    exact ⟨⟨J11.1.1,by linarith only [J11.1.2,Kp,m0p,m1p,m2p]⟩,by linarith only [J11.2,d0p,d1p,d2p]⟩
  · change (0≤((F1 (F2 ((0:ℝ))))+(F2 (F1 ((0:ℝ)))))/2 ∧ ((F1 (F2 ((0:ℝ))))+(F2 (F1 ((0:ℝ)))))/2≤K) ∧ |((G1 (G2 ((0:ℝ))))+(G2 (G1 ((0:ℝ)))))/2-((F1 (F2 ((0:ℝ))))+(F2 (F1 ((0:ℝ)))))/2|≤d0+d1+d2
    exact ⟨⟨J12.1.1,by linarith only [J12.1.2,Kp,m0p,m1p,m2p]⟩,by linarith only [J12.2,d0p,d1p,d2p]⟩
  · change (0≤F0 (F1 (F2 ((0:ℝ)))) ∧ F0 (F1 (F2 ((0:ℝ))))≤K) ∧ |G0 (G1 (G2 ((0:ℝ))))-F0 (F1 (F2 ((0:ℝ))))|≤d0+d1+d2
    exact ⟨⟨J13.1.1,by linarith only [J13.1.2,Kp,m0p,m1p,m2p]⟩,by linarith only [J13.2,d0p,d1p,d2p]⟩
  · change (0≤F0 (F2 (F1 ((0:ℝ)))) ∧ F0 (F2 (F1 ((0:ℝ))))≤K) ∧ |G0 (G2 (G1 ((0:ℝ))))-F0 (F2 (F1 ((0:ℝ))))|≤d0+d1+d2
    exact ⟨⟨J14.1.1,by linarith only [J14.1.2,Kp,m0p,m1p,m2p]⟩,by linarith only [J14.2,d0p,d1p,d2p]⟩
  · change (0≤F1 (F0 (F2 ((0:ℝ)))) ∧ F1 (F0 (F2 ((0:ℝ))))≤K) ∧ |G1 (G0 (G2 ((0:ℝ))))-F1 (F0 (F2 ((0:ℝ))))|≤d0+d1+d2
    exact ⟨⟨J15.1.1,by linarith only [J15.1.2,Kp,m0p,m1p,m2p]⟩,by linarith only [J15.2,d0p,d1p,d2p]⟩
  · change (0≤F1 (F2 (F0 ((0:ℝ)))) ∧ F1 (F2 (F0 ((0:ℝ))))≤K) ∧ |G1 (G2 (G0 ((0:ℝ))))-F1 (F2 (F0 ((0:ℝ))))|≤d0+d1+d2
    exact ⟨⟨J16.1.1,by linarith only [J16.1.2,Kp,m0p,m1p,m2p]⟩,by linarith only [J16.2,d0p,d1p,d2p]⟩
  · change (0≤F2 (F0 (F1 ((0:ℝ)))) ∧ F2 (F0 (F1 ((0:ℝ))))≤K) ∧ |G2 (G0 (G1 ((0:ℝ))))-F2 (F0 (F1 ((0:ℝ))))|≤d0+d1+d2
    exact ⟨⟨J17.1.1,by linarith only [J17.1.2,Kp,m0p,m1p,m2p]⟩,by linarith only [J17.2,d0p,d1p,d2p]⟩
  · change (0≤F2 (F1 (F0 ((0:ℝ)))) ∧ F2 (F1 (F0 ((0:ℝ))))≤K) ∧ |G2 (G1 (G0 ((0:ℝ))))-F2 (F1 (F0 ((0:ℝ))))|≤d0+d1+d2
    exact ⟨⟨J18.1.1,by linarith only [J18.1.2,Kp,m0p,m1p,m2p]⟩,by linarith only [J18.2,d0p,d1p,d2p]⟩
  · change (0≤((F0 (((F1 (F2 ((0:ℝ))))+(F2 (F1 ((0:ℝ)))))/2))+(F1 (((F2 (F0 ((0:ℝ))))+(F0 (F2 ((0:ℝ)))))/2))+(F2 (((F0 (F1 ((0:ℝ))))+(F1 (F0 ((0:ℝ)))))/2)))/3 ∧ ((F0 (((F1 (F2 ((0:ℝ))))+(F2 (F1 ((0:ℝ)))))/2))+(F1 (((F2 (F0 ((0:ℝ))))+(F0 (F2 ((0:ℝ)))))/2))+(F2 (((F0 (F1 ((0:ℝ))))+(F1 (F0 ((0:ℝ)))))/2)))/3≤K) ∧ |((G0 (((G1 (G2 ((0:ℝ))))+(G2 (G1 ((0:ℝ)))))/2))+(G1 (((G2 (G0 ((0:ℝ))))+(G0 (G2 ((0:ℝ)))))/2))+(G2 (((G0 (G1 ((0:ℝ))))+(G1 (G0 ((0:ℝ)))))/2)))/3-((F0 (((F1 (F2 ((0:ℝ))))+(F2 (F1 ((0:ℝ)))))/2))+(F1 (((F2 (F0 ((0:ℝ))))+(F0 (F2 ((0:ℝ)))))/2))+(F2 (((F0 (F1 ((0:ℝ))))+(F1 (F0 ((0:ℝ)))))/2)))/3|≤d0+d1+d2
    exact ⟨⟨J19.1.1,by linarith only [J19.1.2,Kp,m0p,m1p,m2p]⟩,by linarith only [J19.2,d0p,d1p,d2p]⟩
#print axioms four_panel_close_bounded
end
end OrderValue
