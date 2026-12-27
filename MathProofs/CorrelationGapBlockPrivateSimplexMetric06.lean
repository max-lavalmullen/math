import MathProofs.CorrelationGapBlockPrivateSimplex06
import MathProofs.CorrelationGapBlockMetricCell04
import MathProofs.CorrelationGapBlockPrivateSimplexMetricCore
namespace MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.DiameterGrid.PrivateSimplex06.Metric
open Finset MathProofs.FiniteMomentCompression MathProofs.DiametralMixtures
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem support_eq:S=MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.DiameterGrid.MetricCell04.S:=by decide +kernel
theorem cv:∀i:Fin 11,MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.DiameterGrid.MetricCell04.c (pivot i)=W i:=by decide +kernel
theorem coff:∀x:Fin 20,x∉univ.image pivot→MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.DiameterGrid.MetricCell04.c x=0:=by decide +kernel
theorem readout (u v:Fin 11→ℝ):
    (∑x,(MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.DiameterGrid.MetricCell04.c x:ℝ)*|mixtureDiff (fun i=>lawAffine (a (ids i)) (b (ids i)) ((23/21:ℚ):ℝ)) u v x|)=(dotMoment (fun j=>(w j:ℝ)) (target ((23/21:ℚ):ℝ)))*(∑i,|u i-v i|):=by
  exact weighted_readout_scale (fun i=>lawAffine (a (ids i)) (b (ids i)) ((23/21:ℚ):ℝ)) pivot (by decide +kernel) (fun i=>(W i:ℝ)) _ center_pos (fun i=>by change 0 < (W i:ℝ);exact_mod_cast wp i)
    (fun x=>(MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.DiameterGrid.MetricCell04.c x:ℝ)) (fun i=>by change (MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.DiameterGrid.MetricCell04.c (pivot i):ℝ)=(W i:ℝ);exact_mod_cast cv i) (fun x hx=>by change (MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.DiameterGrid.MetricCell04.c x:ℝ)=0;exact_mod_cast coff x hx) private_entry u v
theorem diff_data (u v:Fin 11→ℝ)(un:∀i,0 ≤ u i)(vn:∀i,0 ≤ v i)(us:∑i,u i=1)(vs:∑i,v i=1):
    (∀x,x∉MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.DiameterGrid.MetricCell04.S→ mixtureDiff (fun i=>lawAffine (a (ids i)) (b (ids i)) ((23/21:ℚ):ℝ)) u v x=0)∧(∀j,∑x,mixtureDiff (fun i=>lawAffine (a (ids i)) (b (ids i)) ((23/21:ℚ):ℝ)) u v x*feat x j=0):=by
  obtain ⟨_,u0,um⟩:=mixture_feasible  u un us
  obtain ⟨_,v0,vm⟩:=mixture_feasible  v vn vs
  constructor
  · intro x hx
    have H:x∉S:=by rwa [support_eq]
    unfold mixtureDiff;rw [u0 x H,v0 x H,sub_self]
  · intro j;simp_rw [mixtureDiff,sub_mul,sum_sub_distrib,um j,vm j,sub_self]
theorem lower (u v:Fin 11→ℝ)(un:∀i,0 ≤ u i)(vn:∀i,0 ≤ v i)(us:∑i,u i=1)(vs:∑i,v i=1):
    (((-118:ℚ):ℝ)*((23/21:ℚ):ℝ)+((404/3:ℚ):ℝ))/((524:ℚ):ℝ)*MathProofs.DiametralMixtures.tv u v ≤ MathProofs.DiametralMixtures.tv (MathProofs.DiametralMixtures.mix (fun i=>lawAffine (a (ids i)) (b (ids i)) ((23/21:ℚ):ℝ)) u) (MathProofs.DiametralMixtures.mix (fun i=>lawAffine (a (ids i)) (b (ids i)) ((23/21:ℚ):ℝ)) v):=by
  obtain ⟨off,mom⟩:=diff_data  u v un vn us vs
  have H:=inverse_metric_core (fun i=>lawAffine (a (ids i)) (b (ids i)) ((23/21:ℚ):ℝ)) u v (fun x=>(MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.DiameterGrid.MetricCell04.c x:ℝ)) (dotMoment (fun j=>(w j:ℝ)) (target ((23/21:ℚ):ℝ))) (MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.DiameterGrid.MetricCell04.K:ℝ) (by norm_num [MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.DiameterGrid.MetricCell04.K])
    (readout  u v) (MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.DiameterGrid.MetricCell04.dual_bound _ off mom).1
  rw [scale] at H
  exact H
theorem lower_eq (u v:Fin 11→ℝ)(un:∀i,0 ≤ u i)(vn:∀i,0 ≤ v i)(us:∑i,u i=1)(vs:∑i,v i=1):
    (((-118:ℚ):ℝ)*((23/21:ℚ):ℝ)+((404/3:ℚ):ℝ))/((524:ℚ):ℝ)*MathProofs.DiametralMixtures.tv u v=MathProofs.DiametralMixtures.tv (MathProofs.DiametralMixtures.mix (fun i=>lawAffine (a (ids i)) (b (ids i)) ((23/21:ℚ):ℝ)) u) (MathProofs.DiametralMixtures.mix (fun i=>lawAffine (a (ids i)) (b (ids i)) ((23/21:ℚ):ℝ)) v) ↔
    ∃t:ℝ,mixtureDiff (fun i=>lawAffine (a (ids i)) (b (ids i)) ((23/21:ℚ):ℝ)) u v=fun x=>t*(MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.DiameterGrid.MetricCell04.circuit x:ℝ):=by
  obtain ⟨off,mom⟩:=diff_data  u v un vn us vs
  have H:=inverse_metric_eq_core (fun i=>lawAffine (a (ids i)) (b (ids i)) ((23/21:ℚ):ℝ)) u v (fun x=>(MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.DiameterGrid.MetricCell04.c x:ℝ)) (dotMoment (fun j=>(w j:ℝ)) (target ((23/21:ℚ):ℝ))) (MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.DiameterGrid.MetricCell04.K:ℝ) (by norm_num [MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.DiameterGrid.MetricCell04.K]) (readout  u v)
  rw [scale] at H
  exact H.trans (MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.DiameterGrid.MetricCell04.equality_ray _ off mom)
def aQ:Fin 11→ℚ:=![(0:ℚ),(0:ℚ),(0:ℚ),(28/131:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(103/131:ℚ)]
def bQ:Fin 11→ℚ:=![(19/131:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(112/131:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]
theorem witnessQ:(∀i,0 ≤ aQ i∧0 ≤ bQ i)∧∑i,aQ i=1∧∑i,bQ i=1∧rationalTV aQ bQ=1:=by decide +kernel
theorem atQ:∀x:Fin 20,∑i,(aQ i-bQ i)*(a (ids i) x*(23/21:ℚ)+b (ids i) x)=(19/5502:ℚ)*MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.DiameterGrid.MetricCell04.circuit x:=by decide +kernel
theorem witness_ray:mixtureDiff (fun i=>lawAffine (a (ids i)) (b (ids i)) ((23/21:ℚ):ℝ)) (fun i=>(aQ i:ℝ)) (fun i=>(bQ i:ℝ))=fun x=>((((-118:ℚ):ℝ)*((23/21:ℚ):ℝ)+((404/3:ℚ):ℝ))/((1572:ℚ):ℝ))*(MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.DiameterGrid.MetricCell04.circuit x:ℝ):=by
  funext x
  unfold mixtureDiff MathProofs.DiametralMixtures.mix lawAffine affineLaw
  rw [←sum_sub_distrib];simp_rw [←sub_mul]
  have E:∑i,((aQ i:ℝ)-(bQ i:ℝ))*((a (ids i) x:ℝ)*((23/21:ℚ):ℝ)+(b (ids i) x:ℝ))=((19/5502:ℚ):ℝ)*(MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.DiameterGrid.MetricCell04.circuit x:ℝ):=by exact_mod_cast atQ x
  norm_num at E ⊢;exact E
theorem sharp_lower :∃u v:Fin 11→ℝ,(∀i,0 ≤ u i)∧(∀i,0 ≤ v i)∧∑i,u i=1∧∑i,v i=1∧MathProofs.DiametralMixtures.tv u v=1∧
    MathProofs.DiametralMixtures.tv (MathProofs.DiametralMixtures.mix (fun i=>lawAffine (a (ids i)) (b (ids i)) ((23/21:ℚ):ℝ)) u) (MathProofs.DiametralMixtures.mix (fun i=>lawAffine (a (ids i)) (b (ids i)) ((23/21:ℚ):ℝ)) v)=(((-118:ℚ):ℝ)*((23/21:ℚ):ℝ)+((404/3:ℚ):ℝ))/((524:ℚ):ℝ):=by
  obtain ⟨N,A,B,C⟩:=witnessQ
  let u:Fin 11→ℝ:=fun i=>(aQ i:ℝ)
  let v:Fin 11→ℝ:=fun i=>(bQ i:ℝ)
  have un:∀i,0 ≤ u i:=by intro i;change 0 ≤ (aQ i:ℝ);exact_mod_cast (N i).1
  have vn:∀i,0 ≤ v i:=by intro i;change 0 ≤ (bQ i:ℝ);exact_mod_cast (N i).2
  have us:∑i,u i=1:=by change (∑i,(aQ i:ℝ))=1;exact_mod_cast A
  have vs:∑i,v i=1:=by change (∑i,(bQ i:ℝ))=1;exact_mod_cast B
  have E:MathProofs.DiametralMixtures.tv u v=1:=by unfold u v;rw [←rational_tv_cast,C];norm_num
  have H:=(lower_eq  u v un vn us vs).mpr ⟨(((-118:ℚ):ℝ)*((23/21:ℚ):ℝ)+((404/3:ℚ):ℝ))/((1572:ℚ):ℝ),witness_ray⟩
  rw [E,mul_one] at H
  exact ⟨u,v,un,vn,us,vs,E,H.symm⟩
#print axioms lower
#print axioms lower_eq
#print axioms sharp_lower
end
end MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.DiameterGrid.PrivateSimplex06.Metric
