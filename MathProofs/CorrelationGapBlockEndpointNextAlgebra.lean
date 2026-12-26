import MathProofs.CorrelationGapBlockEndpointNextSegment
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly
noncomputable section

/-- The two supporting point equations are solved by Cramer's rule. -/
theorem next_affine_algebra (D V U P Q B C g b d:ℝ)
    (hD:0<D)(hd:0<d)
    (G:g=C*V-B*U)(H:b=B*Q-C*P)(J:d=Q*V-P*U):
    (g/(2*D*d))*P+(b/(2*d))*(V/D)=B/(2*D)∧
    (g/(2*D*d))*Q+(b/(2*d))*(U/D)=C/(2*D):=by
  constructor <;> field_simp [hD.ne',hd.ne'] <;> rw [G,H,J] <;> ring

/-- Positivity of the cross-product denominator gives a positive objective-gap slope. -/
theorem next_gap_slope (V U P Q d:ℝ)(hV:0<V)(hd:0<d)(J:d=Q*V-P*U):
    0<Q-P*(U/V):=by
  apply (mul_pos_iff_of_pos_right hV).mp
  have E:(Q-P*(U/V))*V=Q*V-P*U:=by field_simp [hV.ne'] <;> ring
  rw [E,←J]
  exact hd

/-- The nonmatching masks can be excluded from a positive right-neighborhood
because their homogeneous slope is strictly smaller than the endpoint slope. -/
theorem next_strict_sector (D P B g d G0 T w a γ β:ℝ)
    (hD:0<D)(hP:0<P)(hd:0<d)(hT:0<T)
    (H:B*d-P*g>0)
    (HG:G0=T*P)(Hw:w=T*a)(He:γ*P+β*a=B/(2*D)):
    (g/(2*D*d))*G0<γ*G0+β*w:=by
  have E:g/(2*D*d)*P<B/(2*D):=by
    apply (lt_div_iff₀ (by positivity:0<2*D)).mpr
    apply (mul_lt_mul_right hd).mp
    have H':(g/(2*D*d)*P*(2*D))*d=g*P:=by field_simp [hD.ne',hd.ne'] <;> ring
    rw [H']
    nlinarith only [H]
  have F:=mul_lt_mul_of_pos_left E hT
  rw [←He] at F
  rw [HG,Hw]
  nlinarith only [F]

#print axioms next_affine_algebra
#print axioms next_gap_slope
#print axioms next_strict_sector
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly
