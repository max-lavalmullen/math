import MathProofs.CorrelationGapTwoSureAffineBoxCertificate
namespace MathProofs.TwoSureAffineEnvelope
noncomputable section
theorem split_d_at (b:Rectangle)(m:ℚ)(h:m=b.dc)
    (L:BoxBound {b with dh:=m})(R:BoxBound {b with dl:=m}):BoxBound b:=by
  subst m
  exact split_d b L R
theorem split_v_at (b:Rectangle)(m:ℚ)(h:m=b.vc)
    (L:BoxBound {b with vh:=m})(R:BoxBound {b with vl:=m}):BoxBound b:=by
  subst m
  exact split_v b L R
#print axioms split_d_at
#print axioms split_v_at
end
end MathProofs.TwoSureAffineEnvelope
