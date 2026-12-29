import MathProofs.CorrelationGapBlockAllCellFloorData00
namespace MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.DiameterGrid.UniformFloorCertificate.AllCells.FirstFace
open Finset MathProofs.FiniteMomentCompression MathProofs.DiametralMixtures
noncomputable section
set_option maxHeartbeats 0

def C:Finset (Fin 20):={0,4,5,7,10}
def L:Fin 20 → Fin 5 → ℚ:=![![(1:ℚ),(-3/4:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)],![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)],![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)],![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)],![(0:ℚ),(1:ℚ),(-1:ℚ),(1:ℚ),(-3:ℚ)],![(0:ℚ),(0:ℚ),(1:ℚ),(-2:ℚ),(3:ℚ)],![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)],![(0:ℚ),(-1/4:ℚ),(-1/4:ℚ),(1:ℚ),(-3/2:ℚ)],![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)],![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)],![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ)],![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)],![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)],![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)],![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)],![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)],![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)],![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)],![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)],![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]]
def A:Fin 20 → ℚ:=![(1/2:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-3:ℚ),(3:ℚ),(0:ℚ),(-3/2:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]
def B:Fin 20 → ℚ:=![(1/6:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1/2:ℚ),(0:ℚ),(0:ℚ),(1/3:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]
def D:Fin 20 → ℚ:=![(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(3:ℚ),(0:ℚ),(0:ℚ),(-3:ℚ),(0:ℚ),(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]
def law(g t:ℝ)(i:Fin 20):ℝ:=lawAffine A B g i+(D i:ℝ)*t
theorem inverseQ:∀i ∈ C,∀j ∈ C,(∑v,L i v*feature j v)=if i=j then 1 else 0:=by decide +kernel
theorem independent:LinearIndepOn ℝ feat (C:Set (Fin 20)):=by
  apply rank_left_inverse feat C (fun i j=>(L i j:ℝ))
  intro i hi j hj
  have E:=inverseQ i hi j hj
  unfold dotMoment feat
  change (∑v,(L i v:ℝ)*(feature j v:ℝ))=if i=j then 1 else 0
  by_cases K:i=j
  · rw [if_pos K] at E ⊢; exact_mod_cast E
  · rw [if_neg K] at E ⊢; exact_mod_cast E
theorem momA:∀j,∑i,A i*feature i j=slopeTarget j:=by decide +kernel
theorem momB:∀j,∑i,B i*feature i j=interceptTarget j:=by decide +kernel
theorem momD:∀j,∑i,D i*feature i j=0:=by decide +kernel
theorem law_mom(g t:ℝ)(j:Fin 5):∑i,law g t i*feat i j=target g j:=by
  unfold law
  simp_rw [add_mul,sum_add_distrib,affine_moments _ _ g momA momB j]
  have E:(∑i,(D i:ℝ)*feat i j)=0:=by unfold feat;exact_mod_cast momD j
  simp_rw [show ∀i,((D i:ℝ)*t)*feat i j=((D i:ℝ)*feat i j)*t by intro i;ring,←sum_mul,E,zero_mul,add_zero]
theorem offQ:∀i,i ∉ c00.S → A i=0 ∧ B i=0 ∧ D i=0:=by decide +kernel
theorem law_off(g t:ℝ)(i:Fin 20)(hi:i ∉ c00.S):law g t i=0:=by
  obtain ⟨E,F,H⟩:=offQ i hi
  simp [law,lawAffine,affineLaw,E,F,H]
theorem coord0(g t:ℝ):law g t 0=g/2-t+1/6:=by
  have rA:A 0=(1/2:ℚ):=by decide +kernel
  have rB:B 0=(1/6:ℚ):=by decide +kernel
  have rD:D 0=(-1:ℚ):=by decide +kernel
  simp [law,lawAffine,affineLaw,rA,rB,rD]
  <;> ring
theorem coord4(g t:ℝ):law g t 4=-3*g+3*t:=by
  have rA:A 4=(-3:ℚ):=by decide +kernel
  have rB:B 4=(0:ℚ):=by decide +kernel
  have rD:D 4=(3:ℚ):=by decide +kernel
  simp [law,lawAffine,affineLaw,rA,rB,rD]
  <;> ring
theorem coord5(g t:ℝ):law g t 5=3*g:=by
  have rA:A 5=(3:ℚ):=by decide +kernel
  have rB:B 5=(0:ℚ):=by decide +kernel
  have rD:D 5=(0:ℚ):=by decide +kernel
  simp [law,lawAffine,affineLaw,rA,rB,rD]
  <;> ring
theorem coord7(g t:ℝ):law g t 7=1/2-3*g/2-3*t:=by
  have rA:A 7=(-3/2:ℚ):=by decide +kernel
  have rB:B 7=(1/2:ℚ):=by decide +kernel
  have rD:D 7=(-3:ℚ):=by decide +kernel
  simp [law,lawAffine,affineLaw,rA,rB,rD]
  <;> ring
theorem coord9(g t:ℝ):law g t 9=t:=by
  have rA:A 9=(0:ℚ):=by decide +kernel
  have rB:B 9=(0:ℚ):=by decide +kernel
  have rD:D 9=(1:ℚ):=by decide +kernel
  simp [law,lawAffine,affineLaw,rA,rB,rD]
  <;> ring
theorem coord10(g t:ℝ):law g t 10=g+1/3:=by
  have rA:A 10=(1:ℚ):=by decide +kernel
  have rB:B 10=(1/3:ℚ):=by decide +kernel
  have rD:D 10=(0:ℚ):=by decide +kernel
  simp [law,lawAffine,affineLaw,rA,rB,rD]
  <;> ring
theorem cover:∀i ∈ c00.S,i ∉ C → i=9:=by decide +kernel
theorem recover(g:ℝ)(p:Fin 20 → ℝ)(off:∀i,i ∉ c00.S → p i=0)
    (pm:∀j,∑i,p i*feat i j=target g j):p=law g (p 9):=by
  let t:=p 9
  let w:=law g t
  have Z:∀i,i ∉ C → p i-w i=0:=by
    intro i hi
    by_cases M:i ∈ c00.S
    · have h:=cover i M hi
      subst i
      simp [w,t,coord9]
    · simp [w,off i M,law_off g t i M]
  have E:(fun i=>p i-w i)=(fun _:Fin 20=>(0:ℝ)):=by
    apply independent_moment_unique feat C _ _ independent Z (by simp)
    intro j
    simp_rw [sub_mul,sum_sub_distrib,pm j,w,law_mom,sub_self,zero_mul,sum_const_zero]
  funext i
  exact sub_eq_zero.mp (congrFun E i)

theorem member_cases(i:Fin 20)(hi:i ∈ c00.S):i=0 ∨ i=4 ∨ i=5 ∨ i=7 ∨ i=9 ∨ i=10:=by
  have K:∀j ∈ c00.S,j=0 ∨ j=4 ∨ j=5 ∨ j=7 ∨ j=9 ∨ j=10:=by decide +kernel
  exact K i hi
theorem m0:(0:Fin 20) ∈ c00.S:=by decide +kernel
theorem m9:(9:Fin 20) ∈ c00.S:=by decide +kernel

/-- The nonunique uniform-floor optimizers form exactly this line segment;
at the first break (G=1/33) it collapses to a point. -/
theorem optimal_iff(g:ℝ)(gl:0 ≤ g)(gh:g ≤ 1/33)(p:Fin 20 → ℝ)
    (off:∀i,i ∉ c00.S → p i=0)(pm:∀j,∑i,p i*feat i j=target g j):
    (∀i ∈ c00.S,3*g ≤ p i) ↔ ∃t:ℝ,3*g ≤ t ∧ t ≤ 1/6-5*g/2 ∧ p=law g t:=by
  constructor
  · intro H
    have E:=recover g p off pm
    have K:=H 0 m0
    have K0:3*g ≤ law g (p 9) 0:=by simpa only [←E] using K
    rw [coord0] at K0
    exact ⟨p 9,H 9 m9,by linarith only [K0],E⟩
  · rintro ⟨t,tl,th,rfl⟩ i hi
    rcases member_cases i hi with rfl|rfl|rfl|rfl|rfl|rfl
    · rw [coord0];linarith
    · rw [coord4];linarith
    · rw [coord5]
    · rw [coord7];linarith
    · rw [coord9];exact tl
    · rw [coord10];linarith
theorem injective(g:ℝ):Function.Injective (law g):=by
  intro t u E
  have H:=congrFun E 9
  simpa only [coord9] using H
theorem segment_positive(g:ℝ)(gl:0 ≤ g)(gh:g<1/33):3*g<1/6-5*g/2:=by linarith
#print axioms recover
#print axioms optimal_iff
#print axioms injective
#print axioms segment_positive
end
end MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.DiameterGrid.UniformFloorCertificate.AllCells.FirstFace
