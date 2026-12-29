import MathProofs.CorrelationGapBlockMinimumThreeGlobalEndpoint6
import MathProofs.CorrelationGapBlockMinimumThreeDiameterGrid
import MathProofs.CorrelationGapBlockFiniteMomentRankCert
namespace MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.DiameterGrid.EndpointUnique06
open Finset MathProofs.FiniteMomentCompression MathProofs.CorrelationGapBlock MathProofs.CorrelationGapFinite
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def g:ℚ:=(202/177:ℚ)
def S:Finset (Fin 20):={1,2,3,5,6,8,11,12,13,14,15,16,17,18,19}
def U:Finset (Fin 20):={1,2,11,19}
def w:Fin 5→ℚ:=![(81/31:ℚ),(-243/62:ℚ),(81/62:ℚ),(56/31:ℚ),(-59/31:ℚ)]
def L:Fin 20→Fin 5→ℚ:=![![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)],![(65673/59161:ℚ),(39625/118322:ℚ),(-52649/118322:ℚ),(-7184/59161:ℚ),(24472/59161:ℚ)],![(-14238/59161:ℚ),(-16447/118322:ℚ),(44923/118322:ℚ),(-16417/59161:ℚ),(-2776/59161:ℚ)],![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)],![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)],![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)],![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)],![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)],![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)],![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)],![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)],![(-6210/59161:ℚ),(9315/59161:ℚ),(-3105/59161:ℚ),(15427/59161:ℚ),(-15197/59161:ℚ)],![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)],![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)],![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)],![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)],![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)],![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)],![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)],![(814/59161:ℚ),(-1221/59161:ℚ),(407/59161:ℚ),(-898/59161:ℚ),(3059/59161:ℚ)]]
def v:Fin 20→ℚ:=![(0:ℚ),(8/59:ℚ),(20/59:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(30/59:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1/59:ℚ)]
def P(x:Fin 20):ℝ:=(v x:ℝ)
def targetQ:Fin 5→ℚ:=![(1:ℚ),(3:ℚ),(5:ℚ),(3:ℚ),(87/59:ℚ)]
def sharp(p:SortedGrid 3→ℝ):Prop:=(∀x,0≤p x)∧GridMoments p∧(∑x,p x*gridProd x)=1/3+(g:ℝ)∧
  ∀t:ℝ,0≤t→t≤1/6→((1:ℚ):ℝ)≤tvDistance p (massN pt (weight t))
theorem face_eq:S.image fullTypes=EP6.S 0:=by decide +kernel
theorem target_cast(j:Fin 5):((targetQ j:ℚ):ℝ)=target (g:ℝ) j:=by fin_cases j <;> norm_num [targetQ,target,g,Matrix.cons_val_four]
theorem zeroQ:(∑j,w j*targetQ j)=0:=by decide +kernel
theorem nonnegQ:∀i∈S,0≤∑j,w j*feature i j:=by decide +kernel
theorem positiveQ:∀i∈S,i∉U→0<∑j,w j*feature i j:=by decide +kernel
theorem inverseQ:∀i∈U,∀j∈U,(∑k,L i k*feature j k)=if i=j then 1 else 0:=by decide +kernel
theorem vnnQ:∀i,0≤v i:=by decide +kernel
theorem voffQ:∀i,i∉U→v i=0:=by decide +kernel
theorem vmomQ:∀j,∑i,v i*feature i j=targetQ j:=by decide +kernel
theorem independent:LinearIndepOn ℝ feat (U:Set (Fin 20)):=by
  apply rank_left_inverse feat U (fun i j=>(L i j:ℝ))
  intro i hi j hj
  have E:=inverseQ i hi j hj
  unfold dotMoment feat
  change (∑k,(L i k:ℝ)*(feature j k:ℝ))=if i=j then 1 else 0
  by_cases H:i=j
  · rw [if_pos H] at E ⊢
    exact_mod_cast E
  · rw [if_neg H] at E ⊢
    exact_mod_cast E

theorem expose(p:Fin 20→ℝ)(pn:∀i,0≤p i)(ps:posSupport p⊆S)
    (pm:∀j,∑i,p i*feat i j=target (g:ℝ) j):posSupport p⊆U:=by
  apply expose_support p feat (fun j=>(w j:ℝ)) (target (g:ℝ)) S U pn ps pm
  · unfold dotMoment
    simp_rw [←target_cast]
    exact_mod_cast zeroQ
  · intro i hi
    unfold dotMoment feat
    change 0≤(∑j,(w j:ℝ)*(feature i j:ℝ))
    exact_mod_cast nonnegQ i hi
  · intro i hi hu
    unfold dotMoment feat
    change 0<(∑j,(w j:ℝ)*(feature i j:ℝ))
    exact_mod_cast positiveQ i hi hu

theorem feasible:(∀i,0≤P i)∧posSupport P⊆S∧(∀j,∑i,P i*feat i j=target (g:ℝ) j):=by
  refine ⟨?_,?_,?_⟩
  · intro i;unfold P;exact_mod_cast vnnQ i
  · intro i hi
    by_contra N
    have H:U⊆S:=by decide +kernel
    have E:=voffQ i (fun h=>N (H h))
    have Z:P i=0:=by simp [P,E]
    rw [mem_posSupport,Z] at hi
    exact (lt_irrefl 0) hi
  · intro j
    rw [←target_cast]
    unfold P feat
    exact_mod_cast vmomQ j

theorem unique(p:Fin 20→ℝ)(pn:∀i,0≤p i)(ps:posSupport p⊆S)
    (pm:∀j,∑i,p i*feat i j=target (g:ℝ) j):p=P:=by
  apply independent_moment_unique feat U p P independent (support_zero pn (expose p pn ps pm))
  · intro i hi;have E:=voffQ i hi; simp [P,E]
  · intro j;exact (pm j).trans (feasible.2.2 j).symm

theorem actual_support(p:SortedGrid 3→ℝ)(pn:∀x,0≤p x)(pm:GridMoments p)(pp:(∑x,p x*gridProd x)=1/3+(g:ℝ)):
    sharp p ↔ posSupport (weights p)⊆S:=by
  have pg:(∑x,p x*gridProd x)=(((87/59:ℚ)):ℝ):=by rw [pp];norm_num [g]
  have E:=EP6.feasible_supports p pn pm pg
  rw [←face_eq,DiameterGrid.support_iff p S] at E
  constructor
  · rintro ⟨_,_,_,Q⟩;exact E.mp Q
  · intro Q;exact ⟨pn,pm,pp,E.mpr Q⟩

theorem actual_unique(p:SortedGrid 3→ℝ)(HP:sharp p):weights p=P:=
  unique (weights p) (fun i=>HP.1 _) ((actual_support p HP.1 HP.2.1 HP.2.2.1).mp HP)
    (DiameterGrid.moments p (g:ℝ) HP.2.1 HP.2.2.1)

theorem actual_diameter (p q:SortedGrid 3→ℝ)(HP:sharp p)(HQ:sharp q):tvDistance p q=0:=by
  rw [DiameterGrid.tv,actual_unique p HP,actual_unique q HQ]
  simp [MathProofs.DiametralMixtures.tv]

theorem actual_exists:∃p:Law (Ground 3 3),IsPI p (fun _=>1/3)∧sharp (gridProb p):=by
  obtain ⟨pn,ps,pm⟩:=feasible
  obtain ⟨M,PP⟩:=from_moments P (g:ℝ) pm
  have PN:∀x,0≤fromWeights P x:=fun x=>pn _
  have E:sharp (fromWeights P):=(actual_support _ PN M PP).mpr (by rw [weight_roundtrip];exact ps)
  obtain ⟨p,hp,A⟩:=gridMoments_realize (by decide) _ PN M
  refine ⟨p,hp,?_⟩
  rwa [A]

#print axioms expose
#print axioms unique
#print axioms actual_diameter
#print axioms actual_exists
end
end MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.DiameterGrid.EndpointUnique06
