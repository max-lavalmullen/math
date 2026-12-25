import MathProofs.CorrelationGapBlockSharpTVRay
import MathProofs.CorrelationGapBlockNearestOptimal
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
noncomputable section

def SharpAttainer (L:ℕ)(K:ℝ)(q:Law (Ground 3 L)):Prop:=
  ∀q':Law (Ground 3 L),IsPI q' (fun _=>1/3)→expect q' coverage=threeOpt L→
    K*(threeOpt L-expect q coverage)≤tvDistance (gridProb q) (gridProb q')
def SharpRayClass (L:ℕ)(K:ℝ)(c:Fin 4→SortedGrid L)(w:Fin 4→ℝ)(v:SortedGrid L):Prop:=
  (∀q:Law (Ground 3 L),IsPI q (fun _=>1/3)→
    (SharpAttainer L K q↔
      ∃t:ℝ,0≤t∧(∀i,0≤w i-t*gridCoordinate c v i)∧
        gridProb q=perturbMass c w (gridCoordinate c) v t)) ∧
  ∀t:ℝ,0≤t→(∀i,0≤w i-t*gridCoordinate c v i)→
    ∃q:Law (Ground 3 L),IsPI q (fun _=>1/3)∧
      gridProb q=perturbMass c w (gridCoordinate c) v t
theorem attainer_iff_fixed {L:ℕ}(K:ℝ)(p:SortedGrid L→ℝ)
    (H:∀q:Law (Ground 3 L),IsPI q (fun _=>1/3)→
        tvDistance (gridProb q) p≤K*(threeOpt L-expect q coverage))
    (N:SharpNearest L K)(q:Law (Ground 3 L))(hq:IsPI q (fun _=>1/3)):
    SharpAttainer L K q↔tvDistance (gridProb q) p=K*(threeOpt L-expect q coverage):=by
  constructor
  · intro B
    obtain ⟨q',hq',O,V⟩:=N.1 q hq
    have H':=H q' hq'
    rw [O,sub_self,mul_zero] at H'
    have P:=tv_zero_of_nonpos _ _ H'
    apply le_antisymm (H q hq)
    rw [←P]
    exact B q' hq' O
  · intro B q' hq' O
    have H':=H q' hq'
    rw [O,sub_self,mul_zero] at H'
    rw [tv_zero_of_nonpos _ _ H',B]
theorem binary_all_attain (q:Law (Ground 3 1))(hq:IsPI q (fun _=>1/3)):
    SharpAttainer 1 4 q:=by
  intro q' hq' h
  exact (binary_tv q q' hq hq' h).ge
#print axioms attainer_iff_fixed
#print axioms binary_all_attain
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly
