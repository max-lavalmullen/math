import MathProofs.CorrelationGapBlockExceptionCertData
namespace MathProofs.CorrelationGapBlockGridReduction.Small12
open Finset hiding expect
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
noncomputable section
set_option maxHeartbeats 1500000

def exGrid (i:Fin 5):SortedGrid 12:=
  tripleToGrid (exceptionTypes i)
    (by fin_cases i <;> decide) (by fin_cases i <;> decide)
theorem exGrid_inj:Function.Injective exGrid:=by
  intro i j h
  apply exceptionTypes_inj
  exact congrArg toTriple h
def exOff (p:SortedGrid 12→ℝ):ℝ:=∑x,if ∃i,x=exGrid i then 0 else p x
def exMass (t:ℝ)(x:SortedGrid 12):ℝ:=∑i,exceptionWeights t i*pointMass (exGrid i) x
theorem exMass_eval (t:ℝ)(i:Fin 5):exMass t (exGrid i)=exceptionWeights t i:=by
  unfold exMass pointMass
  simp_rw [exGrid_inj.eq_iff]
  simp
theorem exMass_off (t:ℝ)(x:SortedGrid 12)(H:∀i,x≠exGrid i):exMass t x=0:=by
  simp [exMass,pointMass,H]
theorem exLaw_eq (q:Law (Ground 3 12))(t:ℝ)(H:ExceptionalCountLaw q t):
    gridProb q=exMass t:=by
  funext x
  by_cases E:∃i,x=exGrid i
  · obtain ⟨i,rfl⟩:=E
    rw [exMass_eval]
    exact H.mass_eq i
  · have N:∀i,x≠exGrid i:=fun i h=>E ⟨i,h⟩
    rw [exMass_off t x N]
    exact H.other_zero _ (fun i h=>N i ((toTriple_injective 12) h))
theorem ex_tv (p:SortedGrid 12→ℝ)(pn:∀x,0≤p x)(t:ℝ):
    2*tvDistance p (exMass t)=exOff p+∑i,|p (exGrid i)-exceptionWeights t i|:=by
  classical
  have P:∀x,|p x-exMass t x|=(if ∃i,x=exGrid i then 0 else p x)+
      ∑i,|p (exGrid i)-exceptionWeights t i| * pointMass (exGrid i) x:=by
    intro x
    by_cases E:∃i,x=exGrid i
    · obtain ⟨i,rfl⟩:=E
      rw [exMass_eval,if_pos ⟨i,rfl⟩,zero_add]
      unfold pointMass
      simp_rw [exGrid_inj.eq_iff]
      simp
    · have N:∀i,x≠exGrid i:=fun i h=>E ⟨i,h⟩
      simp [exMass_off t x N,abs_of_nonneg (pn x),pointMass,N,E]
  unfold tvDistance exOff
  rw [mul_div_cancel₀ _ (by norm_num: (2:ℝ)≠0)]
  simp_rw [P]
  rw [sum_add_distrib,sum_comm (s:=Finset.univ)]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [←mul_sum,pointMass_sum,mul_one]

def exScore (d:IntCert)(x:SortedGrid 12):ℝ:=
  (intScore d (toTriple x).1 (toTriple x).2.1 (toTriple x).2.2:ℤ)
theorem exScore_eval (d:IntCert)(i:Fin 5):exScore d (exGrid i)=d.f i:=by
  fin_cases i <;> norm_num [exScore,exGrid,toTriple_tripleToGrid,exceptionTypes,intScore] <;> congr 1 <;> decide
theorem exScore_off (d:IntCert)(x:SortedGrid 12)(H:∀i,x≠exGrid i):
    exScore d x=(d.scale/2:ℤ):=by
  have A:∀i,toTriple x≠exceptionTypes i:=fun i h=>H i ((toTriple_injective 12) h)
  have A0:=A 0
  have A1:=A 1
  have A2:=A 2
  have A3:=A 3
  have A4:=A 4
  simp only [exceptionTypes,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.cons_val,Matrix.vecHead,Matrix.vecTail] at A0 A1 A2 A3 A4
  change toTriple x ≠ (4,4,4) at A2
  unfold exScore intScore
  simp [A0,A1,A2,A3,A4]
theorem score_decomp (d:IntCert)(p:SortedGrid 12→ℝ):
    ∑x,p x*exScore d x = (d.scale/2:ℤ)*exOff p+∑i,p (exGrid i)*(d.f i:ℝ):=by
  classical
  have P:∀x,p x*exScore d x=(d.scale/2:ℤ)*(if ∃i,x=exGrid i then 0 else p x)+
       ∑i,p (exGrid i)*(d.f i:ℝ)*pointMass (exGrid i) x:=by
    intro x
    by_cases H:∃i,x=exGrid i
    · obtain ⟨i,rfl⟩:=H
      rw [exScore_eval,if_pos ⟨i,rfl⟩,mul_zero,zero_add]
      unfold pointMass
      simp_rw [exGrid_inj.eq_iff]
      simp
    · have N:∀i,x≠exGrid i:=fun i h=>H ⟨i,h⟩
      rw [exScore_off d x N,if_neg H,mul_comm (p x)]
      simp [pointMass,N]
  simp_rw [P]
  rw [sum_add_distrib,←mul_sum,sum_comm (s:=Finset.univ)]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [←mul_sum,pointMass_sum,mul_one]

theorem exScore_bound (d:IntCert)(H:checkGrid d=true)(x:SortedGrid 12):
    exScore d x≤(d.y 0:ℝ)+(d.y 1:ℝ)*tripleS (toTriple x)+
      (d.y 2:ℝ)*tripleD (toTriple x)+(d.y 3:ℝ)*tripleC (toTriple x)+
      (d.y 4:ℝ)*(9*12^3*gridCost coeff x):=by
  have A:=checkGrid_sound d H x.val.1 x.val.2.1 x.val.2.2 x.prop.1 x.prop.2
  have B:((intScore d (toTriple x).1 (toTriple x).2.1 (toTriple x).2.2:ℤ):ℝ)≤
      ((intBound d (toTriple x).1 (toTriple x).2.1 (toTriple x).2.2:ℤ):ℝ):=by
    exact_mod_cast A
  unfold exScore
  convert B using 1
  push_cast
  norm_num [intBound,intSum,intSq,intCross,intResidual,tripleS,tripleD,tripleC,
    gridCost,coeff,integerCoeff,Coeff.R,poly]
  <;> ring

theorem exScore_gap (d:IntCert)(Hg:checkGrid d=true)(Hm:checkMeta d=true)
    (q:Law (Ground 3 12))(hq:IsPI q (fun _=>1/3)):
    ∑x,gridProb q x*exScore d x≤(d.top:ℝ)+(d.scale:ℝ)*(29744/7)*(threeOpt 12-expect q coverage):=by
  have M:=gridProb_moments (by decide:0<12) q hq
  have G:=gridCost_gap (by decide:0<12) coeff (by norm_num [coeff,integerCoeff]) q hq
  rw [←exact_at_12] at G
  have Gp:0≤threeOpt 12-expect q coverage:=by
    rw [←G]
    apply sum_nonneg
    intro x _
    apply mul_nonneg (gridProb_nonneg q hq x)
    unfold gridCost
    apply div_nonneg
    · have N:=nonneg_grid (toTriple x).1 (toTriple x).2.1 (toTriple x).2.2
      exact N (toTriple_le x).1 (toTriple_le x).2.1 (toTriple_le x).2.2
    · norm_num [coeff,integerCoeff]
  have C:∑x,gridProb q x*exScore d x≤
      ∑x,gridProb q x*((d.y 0:ℝ)+(d.y 1:ℝ)*tripleS (toTriple x)+
      (d.y 2:ℝ)*tripleD (toTriple x)+(d.y 3:ℝ)*tripleC (toTriple x)+
      (d.y 4:ℝ)*(9*12^3*gridCost coeff x)):=by
    apply sum_le_sum
    intro x _
    exact mul_le_mul_of_nonneg_left (exScore_bound d Hg x) (gridProb_nonneg q hq x)
  have E:∑x,gridProb q x*((d.y 0:ℝ)+(d.y 1:ℝ)*tripleS (toTriple x)+
      (d.y 2:ℝ)*tripleD (toTriple x)+(d.y 3:ℝ)*tripleC (toTriple x)+
      (d.y 4:ℝ)*(9*12^3*gridCost coeff x)) =
      (d.y 0:ℝ)+12*(d.y 1:ℝ)+56*(d.y 2:ℝ)+48*(d.y 3:ℝ)+
       (d.y 4:ℝ)*9*12^3*(threeOpt 12-expect q coverage):=by
    simp_rw [mul_add,sum_add_distrib]
    simp_rw [←mul_assoc,mul_comm (gridProb q _)]
    simp_rw [mul_assoc,←mul_sum]
    have F:∑i,gridProb q i*(9*(12^3*gridCost coeff i))=(9*12^3)*(∑i,gridProb q i*gridCost coeff i):=by
      rw [mul_sum];apply sum_congr rfl;intro i _;ring
    rw [M.1,M.2.1,M.2.2.1,M.2.2.2,F,G]
    norm_num
    <;> ring
  rw [E] at C
  have H:=of_decide_eq_true Hm
  have Y:(d.y 0:ℝ)+12*(d.y 1:ℝ)+56*(d.y 2:ℝ)+48*(d.y 3:ℝ)≤d.top:=by
    exact_mod_cast H.2.2.1
  have R:(d.y 4:ℝ)*9*12^3*7≤(d.scale:ℝ)*29744:=by exact_mod_cast H.2.2.2.1
  have R':(d.y 4:ℝ)*9*12^3≤(d.scale:ℝ)*(29744/7):=by linarith
  linarith only [C,Y,mul_le_mul_of_nonneg_right R' Gp]
#print axioms ex_tv
#print axioms exScore_gap
end
end MathProofs.CorrelationGapBlockGridReduction.Small12
