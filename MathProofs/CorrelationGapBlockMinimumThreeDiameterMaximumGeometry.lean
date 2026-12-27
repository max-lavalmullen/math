import MathProofs.CorrelationGapBlockMinimumThreeDiameterMaximumSimplex
import MathProofs.CorrelationGapBlockPrivateSimplexGeometry
namespace MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.DiameterGrid.MaximumSimplex
open Finset MathProofs.FiniteMomentCompression MathProofs.DiametralMixtures
open MathProofs.CorrelationGapBlock MathProofs.CorrelationGapFinite
open SpecialRectangle4
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem nonnegQ:∀i:Fin 11,∀x:Fin 20,0  ≤  V i x:=by decide +kernel
theorem nonnegR(i:Fin 11)(x:Fin 20):0  ≤  P i x:=by unfold P;exact_mod_cast nonnegQ i x
theorem momentR(i:Fin 11)(j:Fin 5):∑x,P i x*feat x j=(m j:ℝ):=by unfold P feat;exact_mod_cast momentsQ i j
theorem offR(i:Fin 11)(x:Fin 20)(hx:x∉S):P i x=0:=by unfold P;exact_mod_cast outsideQ i x hx
theorem privateR(i j:Fin 11):P i (pivot j)=if i=j then (1:ℝ)/(W j:ℝ) else 0:=by
  unfold P
  by_cases H:i=j
  · have E:=privateQ i j;rw [if_pos H] at E ⊢;exact_mod_cast E
  · have E:=privateQ i j;rw [if_neg H] at E ⊢;exact_mod_cast E

theorem mixture_injective:Function.Injective (MathProofs.DiametralMixtures.mix P):=by
  exact private_mixture_injective P pivot (fun i=>(W i:ℝ)) 1 (by norm_num)
    (fun i=>by change 0 < (W i:ℝ);exact_mod_cast wp i) privateR

/-- All convex combinations of the eleven vertices are actual sharp laws. -/
theorem mixture_sharp (a:Fin 11→ℝ)(an:∀i,0  ≤  a i)(asum:∑i,a i=1):
    sharp (fromWeights (MathProofs.DiametralMixtures.mix P a)):=by
  obtain ⟨pn,p0,pm⟩:=private_mixture_feasible feat (fun j=>(m j:ℝ)) S P nonnegR offR momentR a an asum
  let p:=fromWeights (MathProofs.DiametralMixtures.mix P a)
  have nn:∀x,0  ≤  p x:=fun x=>pn _
  have fm:∀j,∑x,MathProofs.DiametralMixtures.mix P a x*feat x j=target (2/3) j:=by
    intro j;rw [target_eq];exact pm j
  obtain ⟨M,PP⟩:=from_moments _ (2/3) fm
  have E:(∑x,p x*gridProd x)=1:=by change (∑x,fromWeights (MathProofs.DiametralMixtures.mix P a) x*gridProd x)=1;rw [PP];norm_num
  have L:((4/5:ℚ):ℝ)<(∑x,p x*gridProd x):=by rw [E];norm_num
  have H:(∑x,p x*gridProd x)<((87/59:ℚ):ℝ):=by rw [E];norm_num
  have sup:supportedOn p (R5.S 0):=by
    rw [←support_eq,DiameterGrid.support_iff p S]
    change posSupport (weights (fromWeights (MathProofs.DiametralMixtures.mix P a))) ⊆ S
    rw [weight_roundtrip]
    intro i hi
    by_contra N
    have I:0 < MathProofs.DiametralMixtures.mix P a i:=(mem_posSupport _ _).mp hi
    rw [p0 i N] at I
    exact (lt_irrefl 0) I
  refine ⟨nn,M,E,?_⟩
  intro t tl th
  have Z:=(R5.unique_support p nn M L H).mpr sup t tl th
  norm_num at Z
  exact Z

/-- The equality fiber is exactly one simplex, and its coefficient vector
is unique. Every vector of coefficients is realized by a pairwise-independent
bit law. -/
theorem actual_simplex_iff(p:SortedGrid 3→ℝ):
    sharp p ↔ ∃a:Fin 11→ℝ,(∀i,0  ≤  a i)∧∑i,a i=1∧weights p=MathProofs.DiametralMixtures.mix P a:=by
  constructor
  · intro H
    obtain ⟨a,an,asum,E,_⟩:=representation p H
    exact ⟨a,an,asum,E⟩
  · rintro ⟨a,an,asum,E⟩
    have F:p=fromWeights (MathProofs.DiametralMixtures.mix P a):=by
      funext x
      obtain ⟨i,rfl⟩:=fullGrid_surj x
      have H:=congrFun E i
      have K:=congrFun (weight_roundtrip (MathProofs.DiametralMixtures.mix P a)) i
      exact H.trans K.symm
    rw [F]
    exact mixture_sharp a an asum

theorem actual_realization(a:Fin 11→ℝ)(an:∀i,0  ≤  a i)(asum:∑i,a i=1):
    ∃q:Law (Ground 3 3),IsPI q (fun _=>1/3)∧sharp (gridProb q)∧weights (gridProb q)=MathProofs.DiametralMixtures.mix P a:=by
  have H:=mixture_sharp a an asum
  obtain ⟨q,hq,E⟩:=gridMoments_realize (by decide) _ H.1 H.2.1
  refine ⟨q,hq,?_,?_⟩
  · rwa [E]
  · rw [E,weight_roundtrip]

theorem signed_segment(t:ℝ):
    score s (P 5) (fun x=>(1-t)*P 6 x+t*P 10 x)=3/4:=by
  have A:=SpecialRectangle4.signed 5 (by decide) 6 (by decide)
  have B:=SpecialRectangle4.signed 5 (by decide) 10 (by decide)
  norm_num at A B
  calc
    _=(1-t)*score s (P 5) (P 6)+t*score s (P 5) (P 10):=by
      unfold score
      have E(x:Fin 20):sg s x*(P 5 x-((1-t)*P 6 x+t*P 10 x))=
        (1-t)*(sg s x*(P 5 x-P 6 x))+t*(sg s x*(P 5 x-P 10 x)):=by ring
      simp_rw [E,sum_add_distrib,←mul_sum]
      ring
    _=3/4:=by rw [A,B];ring

theorem diametral_iff (p q:SortedGrid 3→ℝ)(hp:sharp p)(hq:sharp q):
    tvDistance p q=3/4 ↔
    (weights p=P 5∧∃t:ℝ,0  ≤  t∧t  ≤  1∧weights q=fun x=>(1-t)*P 6 x+t*P 10 x)∨
    (weights q=P 5∧∃t:ℝ,0  ≤  t∧t  ≤  1∧weights p=fun x=>(1-t)*P 6 x+t*P 10 x):=by
  constructor
  · exact weights_classify p q hp hq
  · intro H
    apply le_antisymm (upper p q hp hq)
    rw [DiameterGrid.tv]
    rcases H with ⟨E,t,tl,th,F⟩|⟨E,t,tl,th,F⟩
    · rw [E,F,←signed_segment t]
      exact score_bound _ _ _
    · rw [E,F]
      have T:MathProofs.DiametralMixtures.tv (fun x=>(1-t)*P 6 x+t*P 10 x) (P 5)=
          MathProofs.DiametralMixtures.tv (P 5) (fun x=>(1-t)*P 6 x+t*P 10 x):=by
        unfold MathProofs.DiametralMixtures.tv
        simp_rw [abs_sub_comm (P 5 _) _]
      rw [T,←signed_segment t]
      exact score_bound _ _ _

#print axioms mixture_injective
#print axioms mixture_sharp
#print axioms actual_simplex_iff
#print axioms actual_realization
#print axioms diametral_iff
end
end MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.DiameterGrid.MaximumSimplex
