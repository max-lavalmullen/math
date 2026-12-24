import MathProofs.OrderValuePureBoundary.TwoEscapedAffine
namespace OrderValue
namespace TwoEscapedTwoSure
noncomputable section

theorem affine_two_sure_sharp :
  h4F (fun t=>t) (fun t=>1+t) (fun t=>max 1 t) (fun t=>max (3/2) t)=2 ∧
  r4F (fun t=>t) (fun t=>1+t) (fun t=>max 1 t) (fun t=>max (3/2) t)=25/12:=by
  constructor <;> norm_num [h4F,r4F,hF,avgF,pairF,max_def]

theorem three_affine_one_sure (a b c d:ℝ):
    h4F (fun t=>a+t) (fun t=>b+t) (fun t=>c+t) (fun t=>max d t)=
    r4F (fun t=>a+t) (fun t=>b+t) (fun t=>c+t) (fun t=>max d t):=by
  simp only [h4F,r4F,hF,avgF,pairF]
  ring_nf

theorem four_affine (a b c d:ℝ):
    h4F (fun t=>a+t) (fun t=>b+t) (fun t=>c+t) (fun t=>d+t)=
    r4F (fun t=>a+t) (fun t=>b+t) (fun t=>c+t) (fun t=>d+t):=by
  simp [h4F,r4F,hF,avgF,pairF]
  ring

#print axioms affine_two_sure_sharp
#print axioms three_affine_one_sure
#print axioms four_affine
end
end TwoEscapedTwoSure
end OrderValue
