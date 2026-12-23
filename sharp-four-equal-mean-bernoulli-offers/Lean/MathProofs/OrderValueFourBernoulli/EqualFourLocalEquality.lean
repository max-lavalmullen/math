import MathProofs.OrderValueFourBernoulli.EqualFourLocalAlgebra
namespace OrderValue
noncomputable section
theorem equal_four_local_formula_eq (r p q : ℝ)
    (hr : r^2=3) (hl : (1732050807:ℝ)/1000000000≤r) (hu : r≤(1732050808:ℝ)/1000000000)
    (p0 : 0≤p) (p1 : p≤1)
    (heq : eq4Rho r*eq4LocalR p q = eq4LocalH p q) : p=eq4P r ∧ q=eq4Q r := by
  let rho:=eq4Rho r
  let P:=eq4P r
  let Q:=eq4Q r
  let u:=eq4U p q
  let v:=eq4V p q
  let A:=(1-4*rho)*Q-6+8*rho
  let B (x : ℝ):=(1-4*rho)*x-12+16*rho
  let D (x : ℝ):=12-3*x-4*Q
  let C (x : ℝ):=A*(4-x)+B x*Q
  let E (x : ℝ):=A*x+B x*(3-Q)
  let G (x y : ℝ):=(1-4*rho)*x*y+(-6+8*rho)*x+(-12+16*rho)*y+58-62*rho
  have UP : P*(3-Q)=2 := by dsimp [P,Q,eq4P,eq4Q]; nlinarith only [hr]
  have VQ : Q*(4-P)=2 := by dsimp [P,Q,eq4P,eq4Q]; nlinarith only [hr]
  have Gzero : G P Q=0 := by
    dsimp [G,P,Q,rho,eq4P,eq4Q,eq4Rho]
    ring_nf
    nlinarith only [hr, congrArg (fun z : ℝ => z*r) hr]
  have dpos : 0<D p := by dsimp [D,Q,eq4Q]; linarith only [p1,hl]
  have C0 : (1:ℝ)/8 ≤ C 0 := by
    dsimp [C,A,B,Q,rho,eq4Q,eq4Rho]
    nlinarith only [hr,hl,hu]
  have C1 : (1:ℝ)/8 ≤ C 1 := by
    dsimp [C,A,B,Q,rho,eq4Q,eq4Rho]
    nlinarith only [hr,hl,hu]
  have E0 : (1:ℝ)/8 ≤ E 0 := by
    dsimp [E,A,B,Q,rho,eq4Q,eq4Rho]
    nlinarith only [hr,hl,hu]
  have E1 : (1:ℝ)/8 ≤ E 1 := by
    dsimp [E,A,B,Q,rho,eq4Q,eq4Rho]
    nlinarith only [hr,hl,hu]
  have DC0 : (1:ℝ)/8 ≤ D 0-C 0 := by
    dsimp [D,C,A,B,Q,rho,eq4Q,eq4Rho]
    nlinarith only [hr,hl,hu]
  have DC1 : (1:ℝ)/8 ≤ D 1-C 1 := by
    dsimp [D,C,A,B,Q,rho,eq4Q,eq4Rho]
    nlinarith only [hr,hl,hu]
  have DE0 : (1:ℝ)/8 ≤ D 0-E 0 := by
    dsimp [D,E,A,B,Q,rho,eq4Q,eq4Rho]
    nlinarith only [hr,hl,hu]
  have DE1 : (1:ℝ)/8 ≤ D 1-E 1 := by
    dsimp [D,E,A,B,Q,rho,eq4Q,eq4Rho]
    nlinarith only [hr,hl,hu]
  have Ca : C p=(1-p)*C 0+p*C 1 := by dsimp [C,B]; ring
  have Ea : E p=(1-p)*E 0+p*E 1 := by dsimp [E,B]; ring
  have Da : D p=(1-p)*D 0+p*D 1 := by dsimp [D]; ring

  have cpos : 0<C p := by
    rw [Ca]
    have K := mul_le_mul_of_nonneg_left C0 (sub_nonneg.2 p1)
    have L := mul_le_mul_of_nonneg_left C1 p0
    nlinarith only [K,L]
  have epos : 0<E p := by
    rw [Ea]
    have K := mul_le_mul_of_nonneg_left E0 (sub_nonneg.2 p1)
    have L := mul_le_mul_of_nonneg_left E1 p0
    nlinarith only [K,L]
  have cdpos : C p<D p := by
    rw [Ca,Da]
    have K := mul_le_mul_of_nonneg_left DC0 (sub_nonneg.2 p1)
    have L := mul_le_mul_of_nonneg_left DC1 p0
    nlinarith only [K,L]
  have edpos : E p<D p := by
    rw [Ea,Da]
    have K := mul_le_mul_of_nonneg_left DE0 (sub_nonneg.2 p1)
    have L := mul_le_mul_of_nonneg_left DE1 p0
    nlinarith only [K,L]
  have usec : u=(3-Q)*(p-P)-p*(q-Q) := by
    dsimp [u,eq4U]
    linarith only [UP]
  have vsec : v= -Q*(p-P)+(4-p)*(q-Q) := by
    dsimp [v,eq4V]
    linarith only [VQ]
  have inv1 : D p*(p-P)=(4-p)*u+p*v := by rw [usec,vsec]; dsimp [D]; ring
  have inv2 : D p*(q-Q)=Q*u+(3-Q)*v := by rw [usec,vsec]; dsimp [D]; ring
  have Gsec : G p q=A*(p-P)+B p*(q-Q) := by
    calc
      G p q=G P Q+A*(p-P)+B p*(q-Q) := by dsimp [G,A,B]; ring
      _=_ := by rw [Gzero]; ring
  have Gmult : D p*G p q=C p*u+E p*v := by
    rw [Gsec]
    calc
      _ = A*(D p*(p-P))+B p*(D p*(q-Q)) := by ring
      _ = _ := by rw [inv1,inv2]; dsimp [C,E]; ring

  have addHinge (c x : ℝ) (c0 : 0<c) (cD : c<D p) : 0≤c*x+D p*max (-x) 0 ∧
      (c*x+D p*max (-x) 0=0 → x=0) := by
    rcases le_total 0 x with xn|xn
    · rw [max_eq_right (neg_nonpos.2 xn),mul_zero,add_zero]
      exact ⟨mul_nonneg c0.le xn,fun h=>(mul_eq_zero.mp h).resolve_left c0.ne'⟩
    · rw [max_eq_left (neg_nonneg.2 xn)]
      have eq : c*x+D p*(-x)=(D p-c)*(-x) := by ring
      rw [eq]
      exact ⟨mul_nonneg (sub_pos.2 cD).le (neg_nonneg.2 xn),
        fun h=>neg_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (sub_pos.2 cD).ne')⟩
  have K := addHinge (C p) u cpos cdpos
  have L := addHinge (E p) v epos edpos
  have eq : 24*(eq4LocalH p q-rho*eq4LocalR p q)=G p q+max (-u) 0+max (-v) 0 := by
    dsimp [eq4LocalH,eq4LocalR,G,u,v]
    ring
  have T : G p q+max (-u) 0+max (-v) 0=0 := by linarith only [eq,heq]
  have T' : (C p*u+D p*max (-u) 0)+(E p*v+D p*max (-v) 0)=0 := by
    have H := congrArg (fun x : ℝ => D p*x) T
    change D p*(G p q+max (-u) 0+max (-v) 0)=D p*0 at H
    rw [mul_zero] at H
    linear_combination H-Gmult
  have U : u=0 := K.2 (by linarith only [T',K.1,L.1])
  have V : v=0 := L.2 (by linarith only [T',K.1,L.1])
  rw [U,V,mul_zero,mul_zero,add_zero] at inv1 inv2
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp inv1).resolve_left dpos.ne'),
    sub_eq_zero.mp ((mul_eq_zero.mp inv2).resolve_left dpos.ne')⟩

#print axioms equal_four_local_formula_eq
end
end OrderValue
