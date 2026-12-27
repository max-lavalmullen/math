import MathProofs.CorrelationGapBlockPrivateSimplex
import MathProofs.CorrelationGapBlockFiniteMomentRankCert
import MathProofs.CorrelationGapBlockMinimumThreeDiameterSpecialRectangle4
import MathProofs.CorrelationGapBlockMinimumThreeGlobalGroup5
namespace MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.DiameterGrid.MaximumSimplex
open Finset MathProofs.FiniteMomentCompression MathProofs.DiametralMixtures
open MathProofs.CorrelationGapBlock MathProofs.CorrelationGapFinite
open SpecialRectangle4
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def pivot:Fin 11→Fin 20:=![15,18,17,14,16,13,2,19,12,3,6]
def S:Finset (Fin 20):={1,2,3,5,6,8,11,12,13,14,15,16,17,18,19}
def C:Finset (Fin 20):={1,5,8,11}
def w:Fin 5→ℚ:=![(-2:ℚ),(0:ℚ),(2:ℚ),(-4:ℚ),(5:ℚ)]
def W:Fin 11→ℚ:=![(21:ℚ),(48:ℚ),(28:ℚ),(12:ℚ),(14:ℚ),(4:ℚ),(6:ℚ),(79:ℚ),(7:ℚ),(16:ℚ),(6:ℚ)]
def leftInv:Fin 20→Fin 5→ℚ:=![![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)],![(19/10:ℚ),(-1:ℚ),(1/10:ℚ),(3/10:ℚ),(0:ℚ)],![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)],![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)],![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)],![(-7/5:ℚ),(3/2:ℚ),(-1/10:ℚ),(-4/5:ℚ),(0:ℚ)],![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)],![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)],![(3/10:ℚ),(-1/2:ℚ),(1/5:ℚ),(1/10:ℚ),(0:ℚ)],![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)],![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)],![(1/5:ℚ),(0:ℚ),(-1/5:ℚ),(2/5:ℚ),(0:ℚ)],![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)],![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)],![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)],![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)],![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)],![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)],![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)],![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]]
def m:Fin 5→ℚ:=![1,3,5,3,1]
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
theorem momentsQ:∀i:Fin 11,∀j,∑x,V i x*feature x j=m j:=by decide +kernel
theorem outsideQ:∀i:Fin 11,∀x,x∉S→V i x=0:=by decide +kernel
theorem privateQ:∀i j:Fin 11,V i (pivot j)=if i=j then 1/W j else 0:=by decide +kernel
theorem scale:dotMoment (fun j=>(w j:ℝ)) (fun j=>(m j:ℝ))=1:=by
  norm_num [dotMoment,w,m,Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_succ,Matrix.vecHead,Matrix.vecTail]
theorem represented (p:Fin 20→ℝ)(pn:∀i,0 ≤ p i)(ps:posSupport p ⊆ S)(pm:∀j,∑i,p i*feat i j=(m j:ℝ)):
    ∃lam:Fin 11→ℝ,(∀i,0 ≤ lam i)∧∑i,lam i=1∧p=MathProofs.DiametralMixtures.mix P lam∧∀i,lam i=p (pivot i)*(W i:ℝ):=by
  have wpR(i:Fin 11):0 < (W i:ℝ):=by exact_mod_cast wp i
  have zeroR(x:Fin 20)(hx:x∈C):dotMoment (fun j=>(w j:ℝ)) (feat x)=0:=by unfold dotMoment feat;change (∑j,(w j:ℝ)*(feature x j:ℝ))=0;exact_mod_cast zeroQ x hx
  have pivotR(i:Fin 11):dotMoment (fun j=>(w j:ℝ)) (feat (pivot i))=(W i:ℝ):=by unfold dotMoment feat;change (∑j,(w j:ℝ)*(feature (pivot i) j:ℝ))=(W i:ℝ);exact_mod_cast pivotQ i
  have outsideR(i:Fin 11)(x:Fin 20)(hx:x∉S):P i x=0:=by unfold P;exact_mod_cast outsideQ i x hx
  have momentsR(i:Fin 11)(j:Fin 5):∑x,P i x*feat x j=(m j:ℝ):=by unfold P feat;exact_mod_cast momentsQ i j
  have specialR(i j:Fin 11):P i (pivot j)=if i=j then dotMoment (fun j=>(w j:ℝ)) (fun j=>(m j:ℝ))/(W j:ℝ) else 0:=by
    rw [scale];unfold P;by_cases H:i=j
    · have E:=privateQ i j;rw [if_pos H] at E ⊢;exact_mod_cast E
    · have E:=privateQ i j;rw [if_neg H] at E ⊢;exact_mod_cast E
  obtain ⟨lam,ln,ls,E,F⟩:=private_simplex feat (fun j=>(m j:ℝ)) (fun j=>(w j:ℝ)) S C pivot (by decide +kernel) cover independent (fun i=>(W i:ℝ))
    wpR (by rw [scale];norm_num) zeroR pivotR P outsideR momentsR specialR p pn (support_zero pn ps) pm
  exact ⟨lam,ln,ls,E,by intro i;simpa [scale] using F i⟩
def sharp (p:SortedGrid 3→ℝ):Prop:=(∀x,0 ≤ p x)∧GridMoments p∧(∑x,p x*gridProd x)=1∧
  ∀v:ℝ,0 ≤ v→v ≤ 1/6→1 ≤ tvDistance p (massN pt (weight v))
theorem support_eq:S.image fullTypes=R5.S 0:=by decide +kernel
theorem target_eq:∀j:Fin 5,target (2/3:ℝ) j=(m j:ℝ):=by intro j;fin_cases j <;> norm_num [target,m]
theorem representation (p:SortedGrid 3→ℝ)(H:sharp p):
    ∃lam:Fin 11→ℝ,(∀i,0 ≤ lam i)∧∑i,lam i=1∧weights p=MathProofs.DiametralMixtures.mix P lam∧∀i,lam i=weights p (pivot i)*(W i:ℝ):=by
  obtain ⟨pn,pm,pp,ps⟩:=H
  have l:((4/5:ℚ):ℝ)<(∑x,p x*gridProd x):=by rw [pp];norm_num
  have u:(∑x,p x*gridProd x)<((87/59:ℚ):ℝ):=by rw [pp];norm_num
  have H:=(R5.unique_support p pn pm l u).mp (by intro v vl vh;have E:=ps v vl vh;norm_num;exact E)
  rw [←support_eq,DiameterGrid.support_iff p S] at H
  apply represented (weights p) (fun i=>pn _) H
  intro j
  rw [DiameterGrid.moments p (2/3) pm (by rw [pp];norm_num) j,target_eq]
theorem upper (p q:SortedGrid 3→ℝ)(hp:sharp p)(hq:sharp q):tvDistance p q ≤ 3/4:=by
  obtain ⟨a,an,asum,Pa,_⟩:=representation p hp
  obtain ⟨b,bn,bsum,Qb,_⟩:=representation q hq
  rw [DiameterGrid.tv,Pa,Qb]
  have X:=mixture_tv_upper P a b an bn asum bsum ((3/4:ℚ):ℝ) SpecialRectangle4.upper
  norm_num at X;exact X
theorem weights_classify (p q:SortedGrid 3→ℝ)(hp:sharp p)(hq:sharp q)(E:tvDistance p q=3/4):
    (weights p=P 5∧∃t:ℝ,0 ≤ t∧t ≤ 1∧weights q=fun x=>(1-t)*P 6 x+t*P 10 x)∨
    (weights q=P 5∧∃t:ℝ,0 ≤ t∧t ≤ 1∧weights p=fun x=>(1-t)*P 6 x+t*P 10 x):=by
  obtain ⟨a,an,asum,Pa,_⟩:=representation p hp
  obtain ⟨b,bn,bsum,Qb,_⟩:=representation q hq
  rw [DiameterGrid.tv,Pa,Qb] at E
  have E':MathProofs.DiametralMixtures.tv (MathProofs.DiametralMixtures.mix P a) (MathProofs.DiametralMixtures.mix P b)=((3/4:ℚ):ℝ):=by norm_num;exact E
  rcases (SpecialRectangle4.classify a b an bn asum bsum).mp E' with ⟨A0,B0⟩|⟨B0,A0⟩
  · left
    refine ⟨?_,?_⟩
    · rw [Pa];apply mix_single P a asum 5
      intro j hj;apply le_antisymm _ (an j);by_contra N
      have H:=A0 j (lt_of_not_ge N);change j∈({5}:Finset (Fin 11)) at H;simp at H;exact hj H
    · rw [Qb];apply mix_pair P b bn bsum 6 10 (by decide)
      intro j h6 h10;apply le_antisymm _ (bn j);by_contra N
      have H:=B0 j (lt_of_not_ge N);change j∈({6,10}:Finset (Fin 11)) at H;simp [h6,h10] at H
  · right
    refine ⟨?_,?_⟩
    · rw [Qb];apply mix_single P b bsum 5
      intro j hj;apply le_antisymm _ (bn j);by_contra N
      have H:=A0 j (lt_of_not_ge N);change j∈({5}:Finset (Fin 11)) at H;simp at H;exact hj H
    · rw [Pa];apply mix_pair P a an asum 6 10 (by decide)
      intro j h6 h10;apply le_antisymm _ (an j);by_contra N
      have H:=B0 j (lt_of_not_ge N);change j∈({6,10}:Finset (Fin 11)) at H;simp [h6,h10] at H
#print axioms represented
#print axioms representation
#print axioms upper
#print axioms weights_classify
end
end MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.DiameterGrid.MaximumSimplex
