import MathProofs.OrderValuePureBoundary.FourAffineEdge
import MathProofs.OrderValuePureBoundary.FourGenericBridge
import MathProofs.OrderValueHeterogeneousSure.Main
namespace OrderValue
namespace TwoEscapedTwoSure
open HeterogeneousSure
noncomputable section

def pureStage (escape:Bool)(a:ℝ)(t:ℝ):ℝ:=if escape then a+t else max a t

theorem affineStageShape (a:ℝ)(a0:0≤a):StageShape (fun t=>a+t):=by
  constructor
  · intro x y h;linarith
  · intro t;linarith
  · simpa using a0
  · intro t ht; simp
  · intro x y hx hxy;ring_nf; rfl

theorem one_affine_three_sure (a b c d:ℝ)(a0:0≤a)(b0:0≤b)(c0:0≤c)(d0:0≤d):
    24*r4F (fun t=>a+t) (fun t=>max b t) (fun t=>max c t) (fun t=>max d t)≤
    25*h4F (fun t=>a+t) (fun t=>max b t) (fun t=>max c t) (fun t=>max d t):=by
  let G:=oneRandomStages (fun t=>a+t) (![0,⟨b,b0⟩,⟨c,c0⟩,⟨d,d0⟩]:Fin 4→NNReal) 0
  have E:=heterogeneous_one_random_bound_no_high (n:=4) (by norm_num) _ (affineStageShape a a0)
      (![0,⟨b,b0⟩,⟨c,c0⟩,⟨d,d0⟩]:Fin 4→NNReal) 0
  change 24*revealedOrder G≤25*hiddenOrder G at E
  rw [four_hidden_bridge,four_revealed_bridge] at E
  simpa [G,oneRandomStages] using E

theorem hF_swap01 (A B C:ℝ→ℝ):hF A B C=hF B A C:=by
  unfold hF
  simp only [avgF_swap C A,avgF_swap C B,avgF_swap B A]
  ring

theorem hF_swap12 (A B C:ℝ→ℝ):hF A B C=hF A C B:=by
  unfold hF
  simp only [avgF_swap C A,avgF_swap C B,avgF_swap B A]
  ring

theorem h4_swap01 (A B C D:ℝ→ℝ):h4F A B C D=h4F B A C D:=by
  unfold h4F
  rw [hF_swap01 A B C,hF_swap01 A B D]
  ring

theorem h4_swap12 (A B C D:ℝ→ℝ):h4F A B C D=h4F A C B D:=by
  unfold h4F
  rw [hF_swap01 B C D,hF_swap12 A B C]
  ring

theorem h4_swap23 (A B C D:ℝ→ℝ):h4F A B C D=h4F A B D C:=by
  unfold h4F
  rw [hF_swap12 B C D,hF_swap12 A C D]
  ring

theorem r4_swap01 (A B C D:ℝ→ℝ):r4F A B C D=r4F B A C D:=by unfold r4F;ring
theorem r4_swap12 (A B C D:ℝ→ℝ):r4F A B C D=r4F A C B D:=by unfold r4F;ring
theorem r4_swap23 (A B C D:ℝ→ℝ):r4F A B C D=r4F A B D C:=by unfold r4F;ring

theorem pure_nonnegative (e:Bool)(a:ℝ)(a0:0≤a)(t:ℝ)(t0:0≤t):0≤pureStage e a t:=by
  cases e
  · exact a0.trans (le_max_left a t)
  · exact add_nonneg a0 t0

theorem pure_h4_nonnegative (e f g h:Bool)(a b c d:ℝ)
    (a0:0≤a)(b0:0≤b)(c0:0≤c)(d0:0≤d):
    0≤h4F (pureStage e a) (pureStage f b) (pureStage g c) (pureStage h d):=by
  have pair_nonneg (A B:ℝ→ℝ)(ha:∀ t≥0,0≤A t)(hb:∀ t≥0,0≤B t):0≤avgF A B:=by
    unfold avgF pairF
    exact div_nonneg (add_nonneg (ha _ (hb _ le_rfl)) (hb _ (ha _ le_rfl))) (by norm_num)
  have triple_nonneg (A B C:ℝ→ℝ)(ha:∀ t≥0,0≤A t)(hb:∀ t≥0,0≤B t)(hc:∀ t≥0,0≤C t):0≤hF A B C:=by
    unfold hF
    exact div_nonneg (add_nonneg (add_nonneg (ha _ (pair_nonneg B C hb hc)) (hb _ (pair_nonneg C A hc ha))) (hc _ (pair_nonneg A B ha hb))) (by norm_num)
  unfold h4F
  have A:=pure_nonnegative e a a0
  have B:=pure_nonnegative f b b0
  have C:=pure_nonnegative g c c0
  have D:=pure_nonnegative h d d0
  exact div_nonneg
    (add_nonneg (add_nonneg (add_nonneg (A _ (triple_nonneg _ _ _ B C D)) (B _ (triple_nonneg _ _ _ A C D))) (C _ (triple_nonneg _ _ _ A B D))) (D _ (triple_nonneg _ _ _ A B C))) (by norm_num)

theorem all_sure_eq (a b c d:ℝ)(a0:0≤a)(b0:0≤b)(c0:0≤c)(d0:0≤d):
    h4F (fun t=>max a t) (fun t=>max b t) (fun t=>max c t) (fun t=>max d t)=
    r4F (fun t=>max a t) (fun t=>max b t) (fun t=>max c t) (fun t=>max d t):=by
  have P (x y z:ℝ)(hx:0≤x)(hy:0≤y)(hz:0≤z):
      hF (fun t=>max x t) (fun t=>max y t) (fun t=>max z t)=max x (max y z):=by
    have Q (u v:ℝ)(hu:0≤u)(hv:0≤v):
        avgF (fun t=>max u t) (fun t=>max v t)=max u v:=by
      simp only [avgF,pairF,max_eq_left hu,max_eq_left hv,max_comm v u]
      ring
    rw [hF,Q y z hy hz,Q z x hz hx,Q x y hx hy]
    simp only [max_assoc,max_left_comm,max_comm]
    ring
  rw [h4F,P b c d b0 c0 d0,P a c d a0 c0 d0,P a b d a0 b0 d0,P a b c a0 b0 c0]
  simp only [r4F,pairF,max_eq_left a0,max_eq_left b0,max_eq_left c0,max_eq_left d0,
    max_assoc,max_left_comm,max_comm]
  ring

theorem two_affine_any (a b c d:ℝ)(a0:0≤a)(b0:0≤b)(c0:0≤c)(d0:0≤d):
    24*r4F (fun t=>a+t) (fun t=>b+t) (fun t=>max c t) (fun t=>max d t)≤
    25*h4F (fun t=>a+t) (fun t=>b+t) (fun t=>max c t) (fun t=>max d t):=by
  rcases le_total a b with ab|ba <;> rcases le_total c d with cd|dc
  · exact affine_two_sure_bound a b c d a0 ab c0 cd
  · rw [r4_swap23,h4_swap23];exact affine_two_sure_bound a b d c a0 ab d0 dc
  · rw [r4_swap01,h4_swap01];exact affine_two_sure_bound b a c d b0 ba c0 cd
  · rw [r4_swap01,h4_swap01,r4_swap23,h4_swap23];exact affine_two_sure_bound b a d c b0 ba d0 dc

theorem pureStage_false (a:ℝ):pureStage false a=(fun t=>max a t):=rfl
theorem pureStage_true (a:ℝ):pureStage true a=(fun t=>a+t):=rfl

theorem pure4_bound (e f g h:Bool)(a b c d:ℝ)
    (a0:0≤a)(b0:0≤b)(c0:0≤c)(d0:0≤d):
    24*r4F (pureStage e a) (pureStage f b) (pureStage g c) (pureStage h d)≤
    25*h4F (pureStage e a) (pureStage f b) (pureStage g c) (pureStage h d):=by
  have P:=pure_h4_nonnegative e f g h a b c d a0 b0 c0 d0
  cases e <;> cases f <;> cases g <;> cases h <;> simp only [pureStage_false,pureStage_true] at P ⊢
  · rw [←all_sure_eq a b c d a0 b0 c0 d0];linarith only [P]
  · rw [r4_swap23 (fun t=>max a t) (fun t=>max b t) (fun t=>max c t) (fun t=>d+t),h4_swap23 (fun t=>max a t) (fun t=>max b t) (fun t=>max c t) (fun t=>d+t)]
    rw [r4_swap12 (fun t=>max a t) (fun t=>max b t) (fun t=>d+t) (fun t=>max c t),h4_swap12 (fun t=>max a t) (fun t=>max b t) (fun t=>d+t) (fun t=>max c t)]
    rw [r4_swap01 (fun t=>max a t) (fun t=>d+t) (fun t=>max b t) (fun t=>max c t),h4_swap01 (fun t=>max a t) (fun t=>d+t) (fun t=>max b t) (fun t=>max c t)]
    exact one_affine_three_sure d a b c d0 a0 b0 c0
  · rw [r4_swap12 (fun t=>max a t) (fun t=>max b t) (fun t=>c+t) (fun t=>max d t),h4_swap12 (fun t=>max a t) (fun t=>max b t) (fun t=>c+t) (fun t=>max d t)]
    rw [r4_swap01 (fun t=>max a t) (fun t=>c+t) (fun t=>max b t) (fun t=>max d t),h4_swap01 (fun t=>max a t) (fun t=>c+t) (fun t=>max b t) (fun t=>max d t)]
    exact one_affine_three_sure c a b d c0 a0 b0 d0
  · rw [r4_swap12 (fun t=>max a t) (fun t=>max b t) (fun t=>c+t) (fun t=>d+t),h4_swap12 (fun t=>max a t) (fun t=>max b t) (fun t=>c+t) (fun t=>d+t)]
    rw [r4_swap23 (fun t=>max a t) (fun t=>c+t) (fun t=>max b t) (fun t=>d+t),h4_swap23 (fun t=>max a t) (fun t=>c+t) (fun t=>max b t) (fun t=>d+t)]
    rw [r4_swap01 (fun t=>max a t) (fun t=>c+t) (fun t=>d+t) (fun t=>max b t),h4_swap01 (fun t=>max a t) (fun t=>c+t) (fun t=>d+t) (fun t=>max b t)]
    rw [r4_swap12 (fun t=>c+t) (fun t=>max a t) (fun t=>d+t) (fun t=>max b t),h4_swap12 (fun t=>c+t) (fun t=>max a t) (fun t=>d+t) (fun t=>max b t)]
    exact two_affine_any c d a b c0 d0 a0 b0
  · rw [r4_swap01 (fun t=>max a t) (fun t=>b+t) (fun t=>max c t) (fun t=>max d t),h4_swap01 (fun t=>max a t) (fun t=>b+t) (fun t=>max c t) (fun t=>max d t)]
    exact one_affine_three_sure b a c d b0 a0 c0 d0
  · rw [r4_swap01 (fun t=>max a t) (fun t=>b+t) (fun t=>max c t) (fun t=>d+t),h4_swap01 (fun t=>max a t) (fun t=>b+t) (fun t=>max c t) (fun t=>d+t)]
    rw [r4_swap23 (fun t=>b+t) (fun t=>max a t) (fun t=>max c t) (fun t=>d+t),h4_swap23 (fun t=>b+t) (fun t=>max a t) (fun t=>max c t) (fun t=>d+t)]
    rw [r4_swap12 (fun t=>b+t) (fun t=>max a t) (fun t=>d+t) (fun t=>max c t),h4_swap12 (fun t=>b+t) (fun t=>max a t) (fun t=>d+t) (fun t=>max c t)]
    exact two_affine_any b d a c b0 d0 a0 c0
  · rw [r4_swap01 (fun t=>max a t) (fun t=>b+t) (fun t=>c+t) (fun t=>max d t),h4_swap01 (fun t=>max a t) (fun t=>b+t) (fun t=>c+t) (fun t=>max d t)]
    rw [r4_swap12 (fun t=>b+t) (fun t=>max a t) (fun t=>c+t) (fun t=>max d t),h4_swap12 (fun t=>b+t) (fun t=>max a t) (fun t=>c+t) (fun t=>max d t)]
    exact two_affine_any b c a d b0 c0 a0 d0
  · rw [r4_swap01 (fun t=>max a t) (fun t=>b+t) (fun t=>c+t) (fun t=>d+t),h4_swap01 (fun t=>max a t) (fun t=>b+t) (fun t=>c+t) (fun t=>d+t)]
    rw [r4_swap12 (fun t=>b+t) (fun t=>max a t) (fun t=>c+t) (fun t=>d+t),h4_swap12 (fun t=>b+t) (fun t=>max a t) (fun t=>c+t) (fun t=>d+t)]
    rw [r4_swap23 (fun t=>b+t) (fun t=>c+t) (fun t=>max a t) (fun t=>d+t),h4_swap23 (fun t=>b+t) (fun t=>c+t) (fun t=>max a t) (fun t=>d+t)]
    rw [←three_affine_one_sure b c d a]
    have Q:=pure_h4_nonnegative true true true false b c d a b0 c0 d0 a0
    simp only [pureStage_false,pureStage_true] at Q
    linarith only [Q]
  · exact one_affine_three_sure a b c d a0 b0 c0 d0
  · rw [r4_swap23 (fun t=>a+t) (fun t=>max b t) (fun t=>max c t) (fun t=>d+t),h4_swap23 (fun t=>a+t) (fun t=>max b t) (fun t=>max c t) (fun t=>d+t)]
    rw [r4_swap12 (fun t=>a+t) (fun t=>max b t) (fun t=>d+t) (fun t=>max c t),h4_swap12 (fun t=>a+t) (fun t=>max b t) (fun t=>d+t) (fun t=>max c t)]
    exact two_affine_any a d b c a0 d0 b0 c0
  · rw [r4_swap12 (fun t=>a+t) (fun t=>max b t) (fun t=>c+t) (fun t=>max d t),h4_swap12 (fun t=>a+t) (fun t=>max b t) (fun t=>c+t) (fun t=>max d t)]
    exact two_affine_any a c b d a0 c0 b0 d0
  · rw [r4_swap12 (fun t=>a+t) (fun t=>max b t) (fun t=>c+t) (fun t=>d+t),h4_swap12 (fun t=>a+t) (fun t=>max b t) (fun t=>c+t) (fun t=>d+t)]
    rw [r4_swap23 (fun t=>a+t) (fun t=>c+t) (fun t=>max b t) (fun t=>d+t),h4_swap23 (fun t=>a+t) (fun t=>c+t) (fun t=>max b t) (fun t=>d+t)]
    rw [←three_affine_one_sure a c d b]
    have Q:=pure_h4_nonnegative true true true false a c d b a0 c0 d0 b0
    simp only [pureStage_false,pureStage_true] at Q
    linarith only [Q]
  · exact two_affine_any a b c d a0 b0 c0 d0
  · rw [r4_swap23 (fun t=>a+t) (fun t=>b+t) (fun t=>max c t) (fun t=>d+t),h4_swap23 (fun t=>a+t) (fun t=>b+t) (fun t=>max c t) (fun t=>d+t)]
    rw [←three_affine_one_sure a b d c]
    have Q:=pure_h4_nonnegative true true true false a b d c a0 b0 d0 c0
    simp only [pureStage_false,pureStage_true] at Q
    linarith only [Q]
  · rw [←three_affine_one_sure a b c d]
    have Q:=pure_h4_nonnegative true true true false a b c d a0 b0 c0 d0
    simp only [pureStage_false,pureStage_true] at Q
    linarith only [Q]
  · rw [←four_affine a b c d]
    have Q:=pure_h4_nonnegative true true true true a b c d a0 b0 c0 d0
    simp only [pureStage_false,pureStage_true] at Q
    linarith only [Q]

theorem pure4_actual_bound (e:Fin 4→Bool)(a:Fin 4→ℝ)(a0:∀ i,0≤a i):
    24*revealedOrder (fun i=>pureStage (e i) (a i))≤
    25*hiddenOrder (fun i=>pureStage (e i) (a i)):=by
  rw [four_hidden_bridge,four_revealed_bridge]
  exact pure4_bound _ _ _ _ _ _ _ _ (a0 0) (a0 1) (a0 2) (a0 3)

#print axioms pure4_actual_bound
#print axioms pure4_bound
#print axioms one_affine_three_sure
#print axioms h4_swap01
#print axioms h4_swap12
#print axioms h4_swap23
end
end TwoEscapedTwoSure
end OrderValue
