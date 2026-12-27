import MathProofs.CorrelationGapBlockPrivateSimplexMetric06
import MathProofs.CorrelationGapBlockSimplexRayPairs
namespace MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.DiameterGrid.PrivateSimplex06.Metric
open Finset MathProofs.FiniteMomentCompression MathProofs.DiametralMixtures MathProofs.SimplexRayPairs
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def rayA:Fin 11→ℝ:=fun i=>(aQ i:ℝ)
def rayB:Fin 11→ℝ:=fun i=>(bQ i:ℝ)
theorem disjointQ:∀i:Fin 11,aQ i=0∨bQ i=0:=by decide +kernel
theorem coefficient_ray (u v:Fin 11→ℝ)(un:∀i,0 ≤ u i)(vn:∀i,0 ≤ v i)(us:∑i,u i=1)(vs:∑i,v i=1):
    (((-118:ℚ):ℝ)*((23/21:ℚ):ℝ)+((404/3:ℚ):ℝ))/((524:ℚ):ℝ)*MathProofs.DiametralMixtures.tv u v=MathProofs.DiametralMixtures.tv (mix (fun i=>lawAffine (a (ids i)) (b (ids i)) ((23/21:ℚ):ℝ)) u) (mix (fun i=>lawAffine (a (ids i)) (b (ids i)) ((23/21:ℚ):ℝ)) v) ↔
      ∃t:ℝ,∀i,u i-v i=t*(rayA i-rayB i):=by
  rw [lower_eq  u v un vn us vs]
  have E:(∃t:ℝ,mixtureDiff (fun i=>lawAffine (a (ids i)) (b (ids i)) ((23/21:ℚ):ℝ)) u v=fun x=>t*(MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.DiameterGrid.MetricCell04.circuit x:ℝ)) ↔ (∃t:ℝ,∀x,mixtureDiff (fun i=>lawAffine (a (ids i)) (b (ids i)) ((23/21:ℚ):ℝ)) u v x=t*(MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.DiameterGrid.MetricCell04.circuit x:ℝ)):=by
    constructor
    · rintro ⟨t,H⟩;exact ⟨t,fun x=>congrFun H x⟩
    · rintro ⟨t,H⟩;exact ⟨t,funext H⟩
  rw [E]
  have Tp:0 < (dotMoment (fun j=>(w j:ℝ)) (target ((23/21:ℚ):ℝ))):=center_pos
  have Sp:0 < ((((-118:ℚ):ℝ)*((23/21:ℚ):ℝ)+((404/3:ℚ):ℝ))/((1572:ℚ):ℝ)):=by
    rw [scale] at Tp
    exact div_pos Tp (by norm_num)
  have Wn(i:Fin 11):0 < (W i:ℝ):=by exact_mod_cast wp i
  exact circuit_ray_iff (fun i=>lawAffine (a (ids i)) (b (ids i)) ((23/21:ℚ):ℝ)) pivot (fun i=>(dotMoment (fun j=>(w j:ℝ)) (target ((23/21:ℚ):ℝ)))/(W i:ℝ))
    (fun i=>(div_pos Tp (Wn i)).ne')
    (fun z i=>by have H:=private_coordinate_readout (fun i=>lawAffine (a (ids i)) (b (ids i)) ((23/21:ℚ):ℝ)) pivot (fun i=>(W i:ℝ)) (dotMoment (fun j=>(w j:ℝ)) (target ((23/21:ℚ):ℝ))) private_entry z i;unfold mix at H;rw [H];ring)
    u v rayA rayB (fun x=>(MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.DiameterGrid.MetricCell04.circuit x:ℝ)) ((((-118:ℚ):ℝ)*((23/21:ℚ):ℝ)+((404/3:ℚ):ℝ))/((1572:ℚ):ℝ)) Sp.ne' (fun x=>congrFun witness_ray x)
theorem equality_pairs (u v:Fin 11→ℝ)(un:∀i,0 ≤ u i)(vn:∀i,0 ≤ v i)(us:∑i,u i=1)(vs:∑i,v i=1):
    (((-118:ℚ):ℝ)*((23/21:ℚ):ℝ)+((404/3:ℚ):ℝ))/((524:ℚ):ℝ)*MathProofs.DiametralMixtures.tv u v=MathProofs.DiametralMixtures.tv (mix (fun i=>lawAffine (a (ids i)) (b (ids i)) ((23/21:ℚ):ℝ)) u) (mix (fun i=>lawAffine (a (ids i)) (b (ids i)) ((23/21:ℚ):ℝ)) v) ↔
     ∃ (s:ℝ)(c:Fin 11→ℝ),0 ≤ s∧s ≤ 1∧(∀i,0 ≤ c i)∧∑i,c i=1-s∧
        ((∀i,u i=s*rayA i+c i∧v i=s*rayB i+c i)∨(∀i,v i=s*rayA i+c i∧u i=s*rayB i+c i)):=by
  obtain ⟨N,A,B,_⟩:=witnessQ
  apply (coefficient_ray  u v un vn us vs).trans
  apply ray_pair_classification u v rayA rayB un vn us vs
  · intro i;change 0 ≤ (aQ i:ℝ);exact_mod_cast (N i).1
  · intro i;change 0 ≤ (bQ i:ℝ);exact_mod_cast (N i).2
  · unfold rayA;exact_mod_cast A
  · unfold rayB;exact_mod_cast B
  · intro i;rcases disjointQ i with H|H
    · left;unfold rayA;exact_mod_cast H
    · right;unfold rayB;exact_mod_cast H
#print axioms coefficient_ray
#print axioms equality_pairs
end
end MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.DiameterGrid.PrivateSimplex06.Metric
