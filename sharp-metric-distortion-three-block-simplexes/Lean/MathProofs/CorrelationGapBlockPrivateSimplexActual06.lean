import MathProofs.CorrelationGapBlockPrivateSimplex06
import MathProofs.CorrelationGapBlockMinimumThreeGlobalGroup5
namespace MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.DiameterGrid.PrivateSimplex06.Actual
open Finset MathProofs.FiniteMomentCompression MathProofs.DiametralMixtures
open MathProofs.CorrelationGapBlock MathProofs.CorrelationGapFinite
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def sharp(p:SortedGrid 3→ℝ):Prop:=(∀x,0 ≤ p x)∧GridMoments p∧(∑x,p x*gridProd x)=1/3+((23/21:ℚ):ℝ)∧
  ∀v:ℝ,0 ≤ v→v ≤ 1/6→((0:ℚ):ℝ)*((23/21:ℚ):ℝ)+((1:ℚ):ℝ) ≤ tvDistance p (massN pt (weight v))
theorem support_eq:S.image fullTypes=R5.S 0:=by decide +kernel
theorem support_iff (p:SortedGrid 3→ℝ)(pn:∀x,0 ≤ p x)(pm:GridMoments p)(pp:(∑x,p x*gridProd x)=1/3+((23/21:ℚ):ℝ)):
    sharp p ↔ posSupport (weights p) ⊆ S:=by
  have L:((4/5:ℚ):ℝ)<(∑x,p x*gridProd x):=by rw [pp];norm_num
  have H:(∑x,p x*gridProd x)<((87/59:ℚ):ℝ):=by rw [pp];norm_num
  have E:=R5.unique_support p pn pm L H
  rw [←support_eq,DiameterGrid.support_iff p S] at E
  constructor
  · rintro ⟨_,_,_,P⟩
    apply E.mp
    intro v vl vh;have Z:=P v vl vh;rw [pp];push_cast at Z ⊢;linarith only [Z]
  · intro P;refine ⟨pn,pm,pp,?_⟩
    intro v vl vh;have Z:=(E.mpr P) v vl vh;rw [pp] at Z;push_cast at Z ⊢;linarith only [Z]
theorem actual_mixture (u:Fin 11→ℝ)(un:∀i,0 ≤ u i)(us:∑i,u i=1):
    sharp (fromWeights (MathProofs.DiametralMixtures.mix (fun i=>lawAffine (a (ids i)) (b (ids i)) ((23/21:ℚ):ℝ)) u)):=by
  obtain ⟨pn,p0,pm⟩:=mixture_feasible  u un us
  obtain ⟨M,P⟩:=from_moments (MathProofs.DiametralMixtures.mix (fun i=>lawAffine (a (ids i)) (b (ids i)) ((23/21:ℚ):ℝ)) u) ((23/21:ℚ):ℝ) pm
  apply (support_iff  _ (fun x=>pn _) M P).mpr
  change posSupport (weights (fromWeights (MathProofs.DiametralMixtures.mix (fun i=>lawAffine (a (ids i)) (b (ids i)) ((23/21:ℚ):ℝ)) u))) ⊆ S
  rw [weight_roundtrip]
  intro i hi;by_contra N
  have I:0 < MathProofs.DiametralMixtures.mix (fun i=>lawAffine (a (ids i)) (b (ids i)) ((23/21:ℚ):ℝ)) u i:=(mem_posSupport _ _).mp hi
  rw [p0 i N] at I;exact (lt_irrefl 0) I
theorem actual_iff (p:SortedGrid 3→ℝ):
    sharp p ↔ ∃u:Fin 11→ℝ,(∀i,0 ≤ u i)∧∑i,u i=1∧weights p=MathProofs.DiametralMixtures.mix (fun i=>lawAffine (a (ids i)) (b (ids i)) ((23/21:ℚ):ℝ)) u:=by
  constructor
  · intro H;obtain ⟨pn,pm,pp,ps⟩:=H
    have S0:=(support_iff  p pn pm pp).mp ⟨pn,pm,pp,ps⟩
    obtain ⟨u,un,us,E,_⟩:=simplex  (weights p) (fun i=>pn _) S0 (DiameterGrid.moments p ((23/21:ℚ):ℝ) pm pp)
    exact ⟨u,un,us,E⟩
  · rintro ⟨u,un,us,E⟩
    have F:p=fromWeights (MathProofs.DiametralMixtures.mix (fun i=>lawAffine (a (ids i)) (b (ids i)) ((23/21:ℚ):ℝ)) u):=by
      funext x;obtain ⟨i,rfl⟩:=fullGrid_surj x
      have H:=congrFun E i
      have K:=congrFun (weight_roundtrip (MathProofs.DiametralMixtures.mix (fun i=>lawAffine (a (ids i)) (b (ids i)) ((23/21:ℚ):ℝ)) u)) i
      exact H.trans K.symm
    rw [F];exact actual_mixture  u un us
theorem actual_realization (u:Fin 11→ℝ)(un:∀i,0 ≤ u i)(us:∑i,u i=1):
    ∃p:Law (Ground 3 3),IsPI p (fun _=>1/3)∧sharp (gridProb p)∧weights (gridProb p)=MathProofs.DiametralMixtures.mix (fun i=>lawAffine (a (ids i)) (b (ids i)) ((23/21:ℚ):ℝ)) u:=by
  have H:=actual_mixture  u un us
  obtain ⟨p,hp,E⟩:=gridMoments_realize (by decide) _ H.1 H.2.1
  refine ⟨p,hp,?_,?_⟩
  · rwa [E]
  · rw [E,weight_roundtrip]
#print axioms actual_iff
#print axioms actual_realization
end
end MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.DiameterGrid.PrivateSimplex06.Actual
