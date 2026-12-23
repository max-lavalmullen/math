import MathProofs.OrderValueFourBernoulli.EqualFourCandidate

namespace OrderValue
noncomputable section

def eq4U (p q : ℝ) : ℝ := p*(3-q)-2
def eq4V (p q : ℝ) : ℝ := q*(4-p)-2
def eq4LocalH (p q : ℝ) : ℝ :=
  (p*q-6*p-12*q+58+max (-eq4U p q) 0+max (-eq4V p q) 0)/24
def eq4LocalR (p q : ℝ) : ℝ := (2*p*q-4*p-8*q+31)/12
def eq4Rho (r : ℝ) : ℝ := (816+100*r)/1019

/-- Algebraic lower envelope for the four chambers surrounding the
equal-mean rare-spike candidate. Valid on the entire p interval;
a separate stage argument identifies where these payoff formulas apply. -/
theorem equal_four_local_formula_bound (r p q : ℝ)
    (hr : r^2=3) (hl : (1732050807:ℝ)/1000000000≤r) (hu : r≤(1732050808:ℝ)/1000000000)
    (p0 : 0≤p) (p1 : p≤1) :
    eq4Rho r*eq4LocalR p q ≤ eq4LocalH p q := by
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
  have C0 : 0 ≤ C 0 := by
    dsimp [C,A,B,Q,rho,eq4Q,eq4Rho]
    nlinarith only [hr,hl,hu]
  have C1 : 0 ≤ C 1 := by
    dsimp [C,A,B,Q,rho,eq4Q,eq4Rho]
    nlinarith only [hr,hl,hu]
  have E0 : 0 ≤ E 0 := by
    dsimp [E,A,B,Q,rho,eq4Q,eq4Rho]
    nlinarith only [hr,hl,hu]
  have E1 : 0 ≤ E 1 := by
    dsimp [E,A,B,Q,rho,eq4Q,eq4Rho]
    nlinarith only [hr,hl,hu]
  have DC0 : 0 ≤ D 0-C 0 := by
    dsimp [D,C,A,B,Q,rho,eq4Q,eq4Rho]
    nlinarith only [hr,hl,hu]
  have DC1 : 0 ≤ D 1-C 1 := by
    dsimp [D,C,A,B,Q,rho,eq4Q,eq4Rho]
    nlinarith only [hr,hl,hu]
  have DE0 : 0 ≤ D 0-E 0 := by
    dsimp [D,E,A,B,Q,rho,eq4Q,eq4Rho]
    nlinarith only [hr,hl,hu]
  have DE1 : 0 ≤ D 1-E 1 := by
    dsimp [D,E,A,B,Q,rho,eq4Q,eq4Rho]
    nlinarith only [hr,hl,hu]
  have Ca : C p=(1-p)*C 0+p*C 1 := by dsimp [C,B]; ring
  have Ea : E p=(1-p)*E 0+p*E 1 := by dsimp [E,B]; ring
  have Da : D p=(1-p)*D 0+p*D 1 := by dsimp [D]; ring
  have Cn : 0 ≤ C p := by rw [Ca]; exact add_nonneg (mul_nonneg (sub_nonneg.2 p1) C0) (mul_nonneg p0 C1)
  have En : 0 ≤ E p := by rw [Ea]; exact add_nonneg (mul_nonneg (sub_nonneg.2 p1) E0) (mul_nonneg p0 E1)
  have CD : C p ≤ D p := by
    rw [Ca,Da]
    nlinarith only [mul_nonneg (sub_nonneg.2 p1) DC0,mul_nonneg p0 DC1]
  have ED : E p ≤ D p := by
    rw [Ea,Da]
    nlinarith only [mul_nonneg (sub_nonneg.2 p1) DE0,mul_nonneg p0 DE1]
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
  have addHinge (c x : ℝ) (c0 : 0≤c) (cD : c ≤ D p) : 0≤c*x+D p*max (-x) 0 := by
    rcases le_total 0 x with xn|xn
    · rw [max_eq_right (neg_nonpos.2 xn),mul_zero,add_zero]
      exact mul_nonneg c0 xn
    · rw [max_eq_left (neg_nonneg.2 xn)]
      have eq : c*x+D p*(-x)=(D p-c)*(-x) := by ring
      rw [eq]
      exact mul_nonneg (sub_nonneg.2 cD) (neg_nonneg.2 xn)
  have non : 0 ≤ D p*(G p q+max (-u) 0+max (-v) 0) := by
    calc
      _ = (D p*G p q)+D p*max (-u) 0+D p*max (-v) 0 := by ring
      _ = (C p*u+D p*max (-u) 0)+(E p*v+D p*max (-v) 0) := by rw [Gmult]; ring
      _ ≥ 0 := add_nonneg (addHinge _ _ Cn CD) (addHinge _ _ En ED)
  have non' : 0 ≤ G p q+max (-u) 0+max (-v) 0 := (mul_nonneg_iff_of_pos_left dpos).1 non
  have eq : 24*(eq4LocalH p q-rho*eq4LocalR p q)=G p q+max (-u) 0+max (-v) 0 := by
    dsimp [eq4LocalH,eq4LocalR,G,u,v]
    ring
  linarith only [eq,non']

#print axioms equal_four_local_formula_bound
end
end OrderValue
