import MathProofs.CorrelationGapBlockPrivateSimplex
import MathProofs.CorrelationGapBlockFiniteMomentRankCert
import MathProofs.CorrelationGapBlockAffineTrajectoryRealization
import MathProofs.CorrelationGapBlockPrivateSimplexGeometry
namespace MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.DiameterGrid.PrivateSimplex09
open Finset MathProofs.FiniteMomentCompression MathProofs.DiametralMixtures
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def ids:Fin 12→Fin 12:=id
def a:Fin 12→Fin 20→ℚ:=![![(0:ℚ),(-7/6:ℚ),(8/3:ℚ),(-19/18:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1/2:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1/18:ℚ)],![(0:ℚ),(0:ℚ),(-15/11:ℚ),(9/11:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(26/11:ℚ),(-21/11:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1/11:ℚ)],![(0:ℚ),(0:ℚ),(-9/8:ℚ),(1/2:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(5/4:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-7/8:ℚ),(0:ℚ),(0:ℚ),(1/4:ℚ)],![(0:ℚ),(0:ℚ),(-12/13:ℚ),(1/2:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(29/26:ℚ),(0:ℚ),(0:ℚ),(-21/26:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(3/26:ℚ)],![(0:ℚ),(0:ℚ),(-3/5:ℚ),(13/40:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(11/20:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-21/40:ℚ),(0:ℚ),(1/4:ℚ)],![(0:ℚ),(0:ℚ),(-3/5:ℚ),(1/2:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(11/20:ℚ),(0:ℚ),(-21/40:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(3/40:ℚ)],![(0:ℚ),(0:ℚ),(-27/59:ℚ),(19/59:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(23/59:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-21/59:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(6/59:ℚ)],![(0:ℚ),(0:ℚ),(-5/13:ℚ),(3/13:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(4/13:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-7/13:ℚ),(5/13:ℚ)],![(0:ℚ),(0:ℚ),(-5/13:ℚ),(23/39:ℚ),(0:ℚ),(0:ℚ),(-7/13:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(4/13:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1/39:ℚ)],![(0:ℚ),(0:ℚ),(-1/4:ℚ),(5/24:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(5/32:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-7/32:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(5/48:ℚ)],![(0:ℚ),(0:ℚ),(-1/4:ℚ),(9/32:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-7/32:ℚ),(0:ℚ),(5/32:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1/32:ℚ)],![(0:ℚ),(0:ℚ),(0:ℚ),(1/2:ℚ),(0:ℚ),(-3/2:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]]
def b:Fin 12→Fin 20→ℚ:=![![(0:ℚ),(16/9:ℚ),(-34/9:ℚ),(46/27:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(4/3:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1/27:ℚ)],![(0:ℚ),(0:ℚ),(26/11:ℚ),(-38/33:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-100/33:ℚ),(32/11:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1/11:ℚ)],![(0:ℚ),(0:ℚ),(2:ℚ),(-2/3:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-4/3:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(4/3:ℚ),(0:ℚ),(0:ℚ),(-1/3:ℚ)],![(0:ℚ),(0:ℚ),(22/13:ℚ),(-2/3:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-44/39:ℚ),(0:ℚ),(0:ℚ),(16/13:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-5/39:ℚ)],![(0:ℚ),(0:ℚ),(6/5:ℚ),(-2/5:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-4/15:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(4/5:ℚ),(0:ℚ),(-1/3:ℚ)],![(0:ℚ),(0:ℚ),(6/5:ℚ),(-2/3:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-4/15:ℚ),(0:ℚ),(4/5:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1/15:ℚ)],![(0:ℚ),(0:ℚ),(58/59:ℚ),(-70/177:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-4/177:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(32/59:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-19/177:ℚ)],![(0:ℚ),(0:ℚ),(34/39:ℚ),(-10/39:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(4/39:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(32/39:ℚ),(-7/13:ℚ)],![(0:ℚ),(0:ℚ),(34/39:ℚ),(-94/117:ℚ),(0:ℚ),(0:ℚ),(32/39:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(4/39:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1/117:ℚ)],![(0:ℚ),(0:ℚ),(2/3:ℚ),(-2/9:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1/3:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1/3:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1/9:ℚ)],![(0:ℚ),(0:ℚ),(2/3:ℚ),(-1/3:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1/3:ℚ),(0:ℚ),(1/3:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)],![(0:ℚ),(0:ℚ),(2/7:ℚ),(-2/3:ℚ),(0:ℚ),(16/7:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-20/21:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1/21:ℚ)]]
def pivot:Fin 12→Fin 20:=![1,11,16,13,17,12,14,18,6,15,8,5]
def S:Finset (Fin 20):={1,2,3,5,6,8,10,11,12,13,14,15,16,17,18,19}
def C:Finset (Fin 20):={2,3,10,19}
def w:Fin 5→ℚ:=![(54:ℚ),(-45:ℚ),(9:ℚ),(25:ℚ),(-21:ℚ)]
def W:Fin 12→ℚ:=![(18:ℚ),(11:ℚ),(24:ℚ),(26:ℚ),(40:ℚ),(40:ℚ),(59:ℚ),(39:ℚ),(39:ℚ),(96:ℚ),(96:ℚ),(14:ℚ)]
def leftInv:Fin 20→Fin 5→ℚ:=![![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)],![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)],![(27/7:ℚ),(-12/7:ℚ),(1/7:ℚ),(2/7:ℚ),(0:ℚ)],![(-12/7:ℚ),(16/21:ℚ),(1/21:ℚ),(-5/21:ℚ),(0:ℚ)],![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)],![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)],![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)],![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)],![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)],![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)],![(-9/7:ℚ),(15/14:ℚ),(-3/14:ℚ),(-2/21:ℚ),(0:ℚ)],![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)],![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)],![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)],![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)],![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)],![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)],![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)],![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)],![(1/7:ℚ),(-5/42:ℚ),(1/42:ℚ),(1/21:ℚ),(0:ℚ)]]
theorem inverseQ:∀i∈C,∀j∈C,(∑k,leftInv i k*feature j k)=if i=j then 1 else 0:=by decide +kernel
theorem independent:LinearIndepOn ℝ feat (C:Set (Fin 20)):=by
  apply rank_left_inverse feat C (fun i j=>(leftInv i j:ℝ))
  intro i hi j hj
  have H:=inverseQ i hi j hj
  unfold dotMoment feat
  by_cases E:i=j
  · rw [if_pos E] at H ⊢
    change (∑k,(leftInv i k:ℝ)*(feature j k:ℝ))=1
    exact_mod_cast H
  · rw [if_neg E] at H ⊢
    change (∑k,(leftInv i k:ℝ)*(feature j k:ℝ))=0
    exact_mod_cast H
theorem cover:∀x∈S,x∈C∨∃i:Fin 12,x=pivot i:=by decide +kernel
theorem wp:∀i:Fin 12,0 < W i:=by decide +kernel
theorem zeroQ:∀x∈C,∑j,w j*feature x j=0:=by decide +kernel
theorem pivotQ:∀i:Fin 12,∑j,w j*feature (pivot i) j=W i:=by decide +kernel
theorem momentA:∀i:Fin 12,∀j,∑x,a (ids i) x*feature x j=slopeTarget j:=by decide +kernel
theorem momentB:∀i:Fin 12,∀j,∑x,b (ids i) x*feature x j=interceptTarget j:=by decide +kernel
theorem outsideQ:∀i:Fin 12,∀x,x∉S→a (ids i) x=0∧b (ids i) x=0:=by decide +kernel
theorem scale (g:ℝ):dotMoment (fun j=>(w j:ℝ)) (target g)=((-21:ℚ):ℝ)*g+((32:ℚ):ℝ):=by
  norm_num [dotMoment,w,target,Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_succ,Matrix.vecHead,Matrix.vecTail] <;> ring
theorem privateA:∀i j:Fin 12,W j*a (ids i) (pivot j)=if i=j then (-21:ℚ) else 0:=by decide +kernel
theorem privateB:∀i j:Fin 12,W j*b (ids i) (pivot j)=if i=j then (32:ℚ) else 0:=by decide +kernel
theorem center_pos (g:ℝ)(gl:((37/26:ℚ):ℝ)<g)(gh:g<((32/21:ℚ):ℝ)):0 < dotMoment (fun j=>(w j:ℝ)) (target g):=by rw [scale];push_cast at *;linarith
theorem private_entry (g:ℝ)(i j:Fin 12):lawAffine (a (ids i)) (b (ids i)) g (pivot j)=if i=j then dotMoment (fun z=>(w z:ℝ)) (target g)/(W j:ℝ) else 0:=by
  have A:=privateA i j
  have B:=privateB i j
  have Wp:(0:ℝ)<(W j:ℝ):=by exact_mod_cast wp j
  rw [scale]
  unfold lawAffine affineLaw
  by_cases H:i=j
  · rw [if_pos H] at A B ⊢
    have E:(W j:ℝ)*(a (ids i) (pivot j):ℝ)=((-21:ℚ):ℝ):=by exact_mod_cast A
    have F:(W j:ℝ)*(b (ids i) (pivot j):ℝ)=((32:ℚ):ℝ):=by exact_mod_cast B
    apply (eq_div_iff Wp.ne').mpr
    calc
      _=g*((W j:ℝ)*(a (ids i) (pivot j):ℝ))+(W j:ℝ)*(b (ids i) (pivot j):ℝ):=by ring
      _= _:=by rw [E,F];ring
  · rw [if_neg H] at A B ⊢
    have E:(W j:ℝ)*(a (ids i) (pivot j):ℝ)=0:=by exact_mod_cast A
    have F:(W j:ℝ)*(b (ids i) (pivot j):ℝ)=0:=by exact_mod_cast B
    change (a (ids i) (pivot j):ℝ)*g+(b (ids i) (pivot j):ℝ)=0
    rw [(mul_eq_zero.mp E).resolve_left Wp.ne',(mul_eq_zero.mp F).resolve_left Wp.ne'];ring
theorem simplex (g:ℝ)(gl:((37/26:ℚ):ℝ)<g)(gh:g<((32/21:ℚ):ℝ))(p:Fin 20→ℝ)(pn:∀i,0 ≤ p i)(ps:posSupport p ⊆ S)(pm:∀j,∑i,p i*feat i j=target g j):
    ∃lam:Fin 12→ℝ,(∀i,0 ≤ lam i)∧∑i,lam i=1∧p=MathProofs.DiametralMixtures.mix (fun i=>lawAffine (a (ids i)) (b (ids i)) g) lam∧
      ∀i,lam i=p (pivot i)*(W i:ℝ)/dotMoment (fun j=>(w j:ℝ)) (target g):=by
  apply private_simplex feat (target g) (fun j=>(w j:ℝ)) S C pivot (by decide +kernel) cover independent (fun i=>(W i:ℝ))
    (fun i=>by change 0 < (W i:ℝ);exact_mod_cast wp i) (center_pos g gl gh) _ _ (fun i=>lawAffine (a (ids i)) (b (ids i)) g)
    _ (fun i=>affine_moments _ _ g (momentA i) (momentB i)) (private_entry g) p pn (support_zero pn ps) pm
  · intro x hx;unfold dotMoment feat;change (∑j,(w j:ℝ)*(feature x j:ℝ))=0;exact_mod_cast zeroQ x hx
  · intro x;unfold dotMoment feat;change (∑j,(w j:ℝ)*(feature (pivot x) j:ℝ))=(W x:ℝ);exact_mod_cast pivotQ x
  · intro i x hx;obtain ⟨A,B⟩:=outsideQ i x hx;simp [lawAffine,affineLaw,A,B]
#print axioms simplex
theorem nonnegL:∀i:Fin 12,∀x:Fin 20,0 ≤ a (ids i) x*(37/26:ℚ)+b (ids i) x:=by decide +kernel
theorem nonnegH:∀i:Fin 12,∀x:Fin 20,0 ≤ a (ids i) x*(32/21:ℚ)+b (ids i) x:=by decide +kernel
theorem mixture_feasible (g:ℝ)(gl:((37/26:ℚ):ℝ)<g)(gh:g<((32/21:ℚ):ℝ)) (u:Fin 12→ℝ)(un:∀i,0 ≤ u i)(usum:∑i,u i=1):
    let p:=MathProofs.DiametralMixtures.mix (fun i=>lawAffine (a (ids i)) (b (ids i)) g) u
    (∀x,0 ≤ p x)∧(∀x,x∉S→p x=0)∧∀j,∑x,p x*feat x j=target g j:=by
  dsimp
  apply private_mixture_feasible feat (target g) S _ _ _ _ u un usum
  · intro i;exact affine_nonnegative _ _ (37/26:ℚ) (32/21:ℚ) g (nonnegL i) (nonnegH i) gl.le gh.le
  · intro i x hx;obtain ⟨A,B⟩:=outsideQ i x hx;simp [lawAffine,affineLaw,A,B]
  · intro i;exact affine_moments _ _ g (momentA i) (momentB i)
theorem mixture_injective (g:ℝ)(gl:((37/26:ℚ):ℝ)<g)(gh:g<((32/21:ℚ):ℝ)):Function.Injective (MathProofs.DiametralMixtures.mix (fun i=>lawAffine (a (ids i)) (b (ids i)) g)):=by
  exact private_mixture_injective _ pivot (fun i=>(W i:ℝ)) _ (center_pos g gl gh) (fun i=>by change 0 < (W i:ℝ);exact_mod_cast wp i) (private_entry g)
#print axioms mixture_feasible
#print axioms mixture_injective
end
end MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.DiameterGrid.PrivateSimplex09
