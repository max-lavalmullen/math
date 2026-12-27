import MathProofs.CorrelationGapBlockPrivateSimplex
import MathProofs.CorrelationGapBlockFiniteMomentRankCert
import MathProofs.CorrelationGapBlockAffineTrajectoryRealization
import MathProofs.CorrelationGapBlockPrivateSimplexGeometry
namespace MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.DiameterGrid.PrivateSimplex06
open Finset MathProofs.FiniteMomentCompression MathProofs.DiametralMixtures
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def ids:Fin 11→Fin 11:=id
def a:Fin 11→Fin 20→ℚ:=![![(0:ℚ),(-9/8:ℚ),(7/3:ℚ),(-7/8:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-7/16:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(5/48:ℚ),(0:ℚ)],![(0:ℚ),(-9/8:ℚ),(39/16:ℚ),(-7/8:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-3/4:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(5/16:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)],![(0:ℚ),(-26/27:ℚ),(53/27:ℚ),(-59/81:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1/3:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(5/81:ℚ)],![(0:ℚ),(-5/12:ℚ),(5/7:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-59/168:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1/56:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1/28:ℚ)],![(0:ℚ),(-23/67:ℚ),(31/67:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(17/67:ℚ),(-59/134:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(9/134:ℚ)],![(0:ℚ),(-8/31:ℚ),(39/31:ℚ),(0:ℚ),(0:ℚ),(-59/31:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(29/31:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1/31:ℚ)],![(0:ℚ),(-27/112:ℚ),(61/168:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-59/336:ℚ),(0:ℚ),(0:ℚ),(1/56:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1/28:ℚ)],![(0:ℚ),(-41/181:ℚ),(45/181:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(38/181:ℚ),(0:ℚ),(0:ℚ),(-59/181:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(17/181:ℚ)],![(0:ℚ),(-11/50:ℚ),(1/25:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(31/25:ℚ),(0:ℚ),(-59/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(3/25:ℚ)],![(0:ℚ),(-20/107:ℚ),(9/107:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(43/107:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-59/107:ℚ),(0:ℚ),(27/107:ℚ)],![(0:ℚ),(-55/309:ℚ),(23/103:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(5/103:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-59/309:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(10/103:ℚ)]]
def b:Fin 11→Fin 20→ℚ:=![![(0:ℚ),(11/8:ℚ),(-20/9:ℚ),(23/24:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(47/48:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-13/144:ℚ),(0:ℚ)],![(0:ℚ),(11/8:ℚ),(-37/16:ℚ),(23/24:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(5/4:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-13/48:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)],![(0:ℚ),(100/81:ℚ),(-154/81:ℚ),(202/243:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(8/9:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-13/243:ℚ)],![(0:ℚ),(11/18:ℚ),(-10/21:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(101/252:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(41/84:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1/42:ℚ)],![(0:ℚ),(106/201:ℚ),(-38/201:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(44/201:ℚ),(101/201:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-4/67:ℚ)],![(0:ℚ),(40/93:ℚ),(-34/31:ℚ),(0:ℚ),(0:ℚ),(202/93:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-52/93:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(5/93:ℚ)],![(0:ℚ),(23/56:ℚ),(-19/252:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(101/504:ℚ),(0:ℚ),(0:ℚ),(41/84:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1/42:ℚ)],![(0:ℚ),(214/543:ℚ),(10/181:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(146/543:ℚ),(0:ℚ),(0:ℚ),(202/543:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-49/543:ℚ)],![(0:ℚ),(29/75:ℚ),(22/75:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-68/75:ℚ),(0:ℚ),(101/75:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-3/25:ℚ)],![(0:ℚ),(112/321:ℚ),(26/107:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(16/321:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(202/321:ℚ),(0:ℚ),(-29/107:ℚ)],![(0:ℚ),(314/927:ℚ),(26/309:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(140/309:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(202/927:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-29/309:ℚ)]]
def pivot:Fin 11→Fin 20:=![18,16,3,6,12,5,8,14,13,17,15]
def S:Finset (Fin 20):={1,2,3,5,6,8,11,12,13,14,15,16,17,18,19}
def C:Finset (Fin 20):={1,2,11,19}
def w:Fin 5→ℚ:=![(162:ℚ),(-243:ℚ),(81:ℚ),(112:ℚ),(-118:ℚ)]
def W:Fin 11→ℚ:=![(228:ℚ),(76:ℚ),(162:ℚ),(336:ℚ),(268:ℚ),(62:ℚ),(672:ℚ),(362:ℚ),(100:ℚ),(214:ℚ),(618:ℚ)]
def leftInv:Fin 20→Fin 5→ℚ:=![![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)],![(99/59:ℚ),(-61/118:ℚ),(-19/118:ℚ),(16/59:ℚ),(0:ℚ)],![(-18/59:ℚ),(-5/118:ℚ),(41/118:ℚ),(-19/59:ℚ),(0:ℚ)],![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)],![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)],![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)],![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)],![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)],![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)],![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)],![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)],![(-27/59:ℚ),(81/118:ℚ),(-27/118:ℚ),(1/59:ℚ),(0:ℚ)],![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)],![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)],![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)],![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)],![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)],![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)],![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)],![(5/59:ℚ),(-15/118:ℚ),(5/118:ℚ),(2/59:ℚ),(0:ℚ)]]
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
theorem cover:∀x∈S,x∈C∨∃i:Fin 11,x=pivot i:=by decide +kernel
theorem wp:∀i:Fin 11,0 < W i:=by decide +kernel
theorem zeroQ:∀x∈C,∑j,w j*feature x j=0:=by decide +kernel
theorem pivotQ:∀i:Fin 11,∑j,w j*feature (pivot i) j=W i:=by decide +kernel
theorem momentA:∀i:Fin 11,∀j,∑x,a (ids i) x*feature x j=slopeTarget j:=by decide +kernel
theorem momentB:∀i:Fin 11,∀j,∑x,b (ids i) x*feature x j=interceptTarget j:=by decide +kernel
theorem outsideQ:∀i:Fin 11,∀x,x∉S→a (ids i) x=0∧b (ids i) x=0:=by decide +kernel
theorem scale (g:ℝ):dotMoment (fun j=>(w j:ℝ)) (target g)=((-118:ℚ):ℝ)*g+((404/3:ℚ):ℝ):=by
  norm_num [dotMoment,w,target,Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_succ,Matrix.vecHead,Matrix.vecTail] <;> ring
theorem privateQ:∀i j:Fin 11,W j*(a (ids i) (pivot j)*(23/21:ℚ)+b (ids i) (pivot j))=if i=j then (-118:ℚ)*(23/21:ℚ)+(404/3:ℚ) else 0:=by decide +kernel
theorem center_pos:0 < dotMoment (fun j=>(w j:ℝ)) (target ((23/21:ℚ):ℝ)):=by rw [scale];norm_num
theorem private_entry (i j:Fin 11):lawAffine (a (ids i)) (b (ids i)) ((23/21:ℚ):ℝ) (pivot j)=if i=j then dotMoment (fun z=>(w z:ℝ)) (target ((23/21:ℚ):ℝ))/(W j:ℝ) else 0:=by
  have V:=privateQ i j
  have Wp:(0:ℝ)<(W j:ℝ):=by exact_mod_cast wp j
  rw [scale]
  unfold lawAffine affineLaw
  by_cases H:i=j
  · rw [if_pos H] at V ⊢
    have E:(W j:ℝ)*((a (ids i) (pivot j):ℝ)*((23/21:ℚ):ℝ)+(b (ids i) (pivot j):ℝ))=((-118:ℚ):ℝ)*((23/21:ℚ):ℝ)+((404/3:ℚ):ℝ):=by exact_mod_cast V
    apply (eq_div_iff Wp.ne').mpr;linarith
  · rw [if_neg H] at V ⊢
    have E:(W j:ℝ)*((a (ids i) (pivot j):ℝ)*((23/21:ℚ):ℝ)+(b (ids i) (pivot j):ℝ))=0:=by exact_mod_cast V
    exact (mul_eq_zero.mp E).resolve_left Wp.ne'
theorem simplex (p:Fin 20→ℝ)(pn:∀i,0 ≤ p i)(ps:posSupport p ⊆ S)(pm:∀j,∑i,p i*feat i j=target ((23/21:ℚ):ℝ) j):
    ∃lam:Fin 11→ℝ,(∀i,0 ≤ lam i)∧∑i,lam i=1∧p=MathProofs.DiametralMixtures.mix (fun i=>lawAffine (a (ids i)) (b (ids i)) ((23/21:ℚ):ℝ)) lam∧
      ∀i,lam i=p (pivot i)*(W i:ℝ)/dotMoment (fun j=>(w j:ℝ)) (target ((23/21:ℚ):ℝ)):=by
  apply private_simplex feat (target ((23/21:ℚ):ℝ)) (fun j=>(w j:ℝ)) S C pivot (by decide +kernel) cover independent (fun i=>(W i:ℝ))
    (fun i=>by change 0 < (W i:ℝ);exact_mod_cast wp i) center_pos _ _ (fun i=>lawAffine (a (ids i)) (b (ids i)) ((23/21:ℚ):ℝ))
    _ (fun i=>affine_moments _ _ ((23/21:ℚ):ℝ) (momentA i) (momentB i)) private_entry p pn (support_zero pn ps) pm
  · intro x hx;unfold dotMoment feat;change (∑j,(w j:ℝ)*(feature x j:ℝ))=0;exact_mod_cast zeroQ x hx
  · intro x;unfold dotMoment feat;change (∑j,(w j:ℝ)*(feature (pivot x) j:ℝ))=(W x:ℝ);exact_mod_cast pivotQ x
  · intro i x hx;obtain ⟨A,B⟩:=outsideQ i x hx;simp [lawAffine,affineLaw,A,B]
#print axioms simplex
theorem nonnegL:∀i:Fin 11,∀x:Fin 20,0 ≤ a (ids i) x*(23/21:ℚ)+b (ids i) x:=by decide +kernel
theorem nonnegH:∀i:Fin 11,∀x:Fin 20,0 ≤ a (ids i) x*(23/21:ℚ)+b (ids i) x:=by decide +kernel
theorem mixture_feasible  (u:Fin 11→ℝ)(un:∀i,0 ≤ u i)(usum:∑i,u i=1):
    let p:=MathProofs.DiametralMixtures.mix (fun i=>lawAffine (a (ids i)) (b (ids i)) ((23/21:ℚ):ℝ)) u
    (∀x,0 ≤ p x)∧(∀x,x∉S→p x=0)∧∀j,∑x,p x*feat x j=target ((23/21:ℚ):ℝ) j:=by
  dsimp
  apply private_mixture_feasible feat (target ((23/21:ℚ):ℝ)) S _ _ _ _ u un usum
  · intro i;exact affine_nonnegative _ _ (23/21:ℚ) (23/21:ℚ) ((23/21:ℚ):ℝ) (nonnegL i) (nonnegH i) (by norm_num:((23/21:ℚ):ℝ) ≤ ((23/21:ℚ):ℝ)) (by norm_num:((23/21:ℚ):ℝ) ≤ ((23/21:ℚ):ℝ))
  · intro i x hx;obtain ⟨A,B⟩:=outsideQ i x hx;simp [lawAffine,affineLaw,A,B]
  · intro i;exact affine_moments _ _ ((23/21:ℚ):ℝ) (momentA i) (momentB i)
theorem mixture_injective :Function.Injective (MathProofs.DiametralMixtures.mix (fun i=>lawAffine (a (ids i)) (b (ids i)) ((23/21:ℚ):ℝ))):=by
  exact private_mixture_injective _ pivot (fun i=>(W i:ℝ)) _ center_pos (fun i=>by change 0 < (W i:ℝ);exact_mod_cast wp i) private_entry
#print axioms mixture_feasible
#print axioms mixture_injective
end
end MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.DiameterGrid.PrivateSimplex06
