import MathProofs.CorrelationGapBlockMinimumThreeDiameterGrid
import MathProofs.CorrelationGapBlockWeightedMomentDual
namespace MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.DiameterGrid.MetricCell01
open Finset MathProofs.FiniteMomentCompression
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def S:Finset (Fin 20):={0,1,2,3,5,6,8,9,10,11,12,13,14,15,16,17,18,19}
def U:Finset (Fin 20):={0,3,15,17,18,19}
def L:Finset (Fin 20):={0,3,15,17,18}
def c:Fin 20→ℚ:=![(0:ℚ),(2:ℚ),(14:ℚ),(36:ℚ),(0:ℚ),(0:ℚ),(14:ℚ),(0:ℚ),(2:ℚ),(0:ℚ),(0:ℚ),(14:ℚ),(38:ℚ),(38:ℚ),(72:ℚ),(116:ℚ),(90:ℚ),(152:ℚ),(242:ℚ),(378:ℚ)]
def K:ℚ:=(5844/25:ℚ)
def y(b:Bool):Fin 5→ℚ:=if b then ![(152:ℚ),(-1191/17:ℚ),(329/17:ℚ),(-410/17:ℚ),(560/17:ℚ)] else ![(-5844/25:ℚ),(1911/25:ℚ),(-537/25:ℚ),(2884/75:ℚ),(-8806/225:ℚ)]
def circuit:Fin 20→ℚ:=![(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6:ℚ),(0:ℚ),(-9:ℚ),(24:ℚ),(-10:ℚ)]
def leftInv:Fin 20→Fin 5→ℚ:=![![(1:ℚ),(-1/3:ℚ),(0:ℚ),(1/9:ℚ),(-1/27:ℚ)],![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)],![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)],![(0:ℚ),(11/60:ℚ),(1/20:ℚ),(-19/90:ℚ),(14/135:ℚ)],![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)],![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)],![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)],![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)],![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)],![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)],![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)],![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)],![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)],![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)],![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)],![(0:ℚ),(-3/5:ℚ),(1/5:ℚ),(4/15:ℚ),(-13/45:ℚ)],![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)],![(0:ℚ),(27/20:ℚ),(-9/20:ℚ),(-1/10:ℚ),(1/15:ℚ)],![(0:ℚ),(-3/5:ℚ),(1/5:ℚ),(-1/15:ℚ),(7/45:ℚ)],![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]]
instance (b:Bool)(x:Fin 20)(s:Bool):Decidable (twoSigns (18:Fin 20) 19 b x s):=by unfold twoSigns;infer_instance
def residual (b:Bool)(x:Fin 20)(s:Bool):ℚ:=(if s then c x else -c x)-∑j,y b j*feature x j
theorem certQ:∀b x s,x∈S→ twoSigns (18:Fin 20) 19 b x s→|residual b x s| ≤ K:=by decide +kernel
theorem strictQ:∀b x s,x∈S→ twoSigns (18:Fin 20) 19 b x s→x∉U→|residual b x s|<K:=by decide +kernel
theorem cast_residual(b:Bool)(x:Fin 20)(s:Bool):
    (residual b x s:ℝ)=signedResidual (fun i=>(c i:ℝ)) feat (fun j=>(y b j:ℝ)) x s:=by
  cases s <;> simp [residual,signedResidual,dotMoment,feat]
theorem dual_bound(d:Fin 20→ℝ)(off:∀x,x∉S→ d x=0)(mom:∀j,∑x,d x*feat x j=0):
    (∑x,(c x:ℝ)*|d x|) ≤ (K:ℝ)*∑x,|d x|∧
    ((∑x,(c x:ℝ)*|d x|)=(K:ℝ)*∑x,|d x|→∀x,x∉U→ d x=0):=by
  apply two_sign_dual (fun i=>(c i:ℝ)) feat (fun b j=>(y b j:ℝ)) S U 18 19 (K:ℝ) _ _ d off mom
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
theorem support_split:∀x:Fin 20,x∉L→ x∈U→x=19:=by decide +kernel
theorem anchorQ:circuit 19=(-10:ℚ):=by decide +kernel
theorem kernel_ray(d:Fin 20→ℝ)(off:∀x,x∉U→ d x=0)(mom:∀j,∑x,d x*feat x j=0):
    ∃t:ℝ,d=fun x=>t*(circuit x:ℝ):=by
  let t:ℝ:=d 19/((-10:ℚ):ℝ)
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
    have A:∑x,(c x:ℝ)*|(circuit x:ℝ)|=((11688:ℚ):ℝ):=by norm_num [c,circuit,Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_succ,Matrix.vecHead,Matrix.vecTail]
    have B:∑x,|(circuit x:ℝ)|=50:=by norm_num [circuit,Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_succ,Matrix.vecHead,Matrix.vecTail]
    rw [A,B];norm_num [K];ring
#print axioms dual_bound
#print axioms kernel_ray
#print axioms equality_ray
end
end MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.DiameterGrid.MetricCell01
