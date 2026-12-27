import MathProofs.CorrelationGapBlockMinimumThreeDiameterGrid
import MathProofs.CorrelationGapBlockWeightedMomentDual
namespace MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.DiameterGrid.MetricCell04
open Finset MathProofs.FiniteMomentCompression
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def S:Finset (Fin 20):={1,2,3,5,6,8,11,12,13,14,15,16,17,18,19}
def U:Finset (Fin 20):={6,8,15,18,19}
def L:Finset (Fin 20):={6,8,15,19}
def c:Fin 20→ℚ:=![(0:ℚ),(0:ℚ),(0:ℚ),(162:ℚ),(0:ℚ),(62:ℚ),(336:ℚ),(0:ℚ),(672:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(268:ℚ),(100:ℚ),(362:ℚ),(618:ℚ),(76:ℚ),(214:ℚ),(228:ℚ),(0:ℚ)]
def K:ℚ:=(524:ℚ)
def y(b:Bool):Fin 5→ℚ:=if b then ![(-236/3:ℚ),(-269:ℚ),(269/3:ℚ),(284/3:ℚ),(-302/3:ℚ)] else ![(319:ℚ),(0:ℚ),(-13:ℚ),(-1/3:ℚ),(-161/9:ℚ)]
def circuit:Fin 20→ℚ:=![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(0:ℚ),(-2:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(2:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ)]
def leftInv:Fin 20→Fin 5→ℚ:=![![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)],![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)],![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)],![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)],![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)],![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)],![(153/164:ℚ),(441/164:ℚ),(-1:ℚ),(-113/492:ℚ),(49/164:ℚ)],![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)],![(-306/205:ℚ),(-923/205:ℚ),(2:ℚ),(-34/205:ℚ),(-57/205:ℚ)],![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)],![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)],![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)],![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)],![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)],![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)],![(1647/1640:ℚ),(5191/1640:ℚ),(-3/2:ℚ),(2189/4920:ℚ),(-61/1640:ℚ)],![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)],![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)],![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)],![(-547/1640:ℚ),(-1731/1640:ℚ),(1/2:ℚ),(-243/1640:ℚ),(81/1640:ℚ)]]
instance (b:Bool)(x:Fin 20)(s:Bool):Decidable (twoSigns (8:Fin 20) 15 b x s):=by unfold twoSigns;infer_instance
def residual (b:Bool)(x:Fin 20)(s:Bool):ℚ:=(if s then c x else -c x)-∑j,y b j*feature x j
theorem certQ:∀b x s,x∈S→ twoSigns (8:Fin 20) 15 b x s→|residual b x s| ≤ K:=by decide +kernel
theorem strictQ:∀b x s,x∈S→ twoSigns (8:Fin 20) 15 b x s→x∉U→|residual b x s|<K:=by decide +kernel
theorem cast_residual(b:Bool)(x:Fin 20)(s:Bool):
    (residual b x s:ℝ)=signedResidual (fun i=>(c i:ℝ)) feat (fun j=>(y b j:ℝ)) x s:=by
  cases s <;> simp [residual,signedResidual,dotMoment,feat]
theorem dual_bound(d:Fin 20→ℝ)(off:∀x,x∉S→ d x=0)(mom:∀j,∑x,d x*feat x j=0):
    (∑x,(c x:ℝ)*|d x|) ≤ (K:ℝ)*∑x,|d x|∧
    ((∑x,(c x:ℝ)*|d x|)=(K:ℝ)*∑x,|d x|→∀x,x∉U→ d x=0):=by
  apply two_sign_dual (fun i=>(c i:ℝ)) feat (fun b j=>(y b j:ℝ)) S U 8 15 (K:ℝ) _ _ d off mom
  · intro b x s hx hs;rw [←cast_residual];exact_mod_cast certQ b x s hx hs
  · intro b x s hx hs hu;rw [←cast_residual];exact_mod_cast strictQ b x s hx hs hu
theorem invQ:∀i∈L,∀j∈L,∑k,leftInv i k*feature j k=if i=j then 1 else 0:=by decide +kernel
theorem independent:LinearIndepOn ℝ feat (L:Set (Fin 20)):=by
  apply rank_left_inverse feat L (fun i j=>(leftInv i j:ℝ))
  intro i hi j hj;have H:=invQ i hi j hj;unfold dotMoment feat;by_cases E:i=j
  · rw [if_pos E] at H ⊢
    change (∑k,(leftInv i k:ℝ)*(feature j k:ℝ))=1
    exact_mod_cast H
  · rw [if_neg E] at H ⊢
    change (∑k,(leftInv i k:ℝ)*(feature j k:ℝ))=0
    exact_mod_cast H
theorem circuitQ:∀j:Fin 5,∑x,circuit x*feature x j=0:=by decide +kernel
theorem circuitR(j:Fin 5):∑x,(circuit x:ℝ)*feat x j=0:=by unfold feat;exact_mod_cast circuitQ j
theorem circuit_off:∀x:Fin 20,x∉U→circuit x=0:=by decide +kernel
theorem support_split:∀x:Fin 20,x∉L→ x∈U→x=18:=by decide +kernel
theorem anchorQ:circuit 18=(-1:ℚ):=by decide +kernel
theorem kernel_ray(d:Fin 20→ℝ)(off:∀x,x∉U→ d x=0)(mom:∀j,∑x,d x*feat x j=0):
    ∃t:ℝ,d=fun x=>t*(circuit x:ℝ):=by
  let t:ℝ:=d 18/((-1:ℚ):ℝ)
  let q:Fin 20→ℝ:=fun x=>t*(circuit x:ℝ)
  let v:Fin 20→ℝ:=fun x=>d x-q x
  have outside(x:Fin 20)(hx:x∉L):v x=0:=by
    by_cases I:x∈U
    · have E:=support_split x hx I;subst x;simp only [v,q,t];rw [anchorQ];norm_num;ring
    · simp [v,q,off x I,circuit_off x I]
  have M(j:Fin 5):∑x,v x*feat x j=0:=by simp_rw [v,q,sub_mul,sum_sub_distrib,mom j,mul_assoc,←mul_sum,circuitR j,mul_zero,sub_self]
  have H:v=(fun _=>0):=independent_moment_unique feat L v _ independent outside (fun _ _=>rfl) (fun j=>by simp [M j])
  refine ⟨t,?_⟩;funext x;exact sub_eq_zero.mp (congrFun H x)
theorem equality_ray(d:Fin 20→ℝ)(off:∀x,x∉S→ d x=0)(mom:∀j,∑x,d x*feat x j=0):
    (∑x,(c x:ℝ)*|d x|)=(K:ℝ)*∑x,|d x| ↔ ∃t:ℝ,d=fun x=>t*(circuit x:ℝ):=by
  constructor
  · intro E;exact kernel_ray d ((dual_bound d off mom).2 E) mom
  · rintro ⟨t,rfl⟩
    simp_rw [abs_mul,show ∀x,(c x:ℝ)*(|t| * |(circuit x:ℝ)|)=|t| * ((c x:ℝ)*|(circuit x:ℝ)|) by intro x;ring,←mul_sum]
    have A:∑x,(c x:ℝ)*|(circuit x:ℝ)|=((3144:ℚ):ℝ):=by norm_num [c,circuit,Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_succ,Matrix.vecHead,Matrix.vecTail]
    have B:∑x,|(circuit x:ℝ)|=6:=by norm_num [circuit,Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_succ,Matrix.vecHead,Matrix.vecTail]
    rw [A,B];norm_num [K];ring
#print axioms dual_bound
#print axioms kernel_ray
#print axioms equality_ray
end
end MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.DiameterGrid.MetricCell04
