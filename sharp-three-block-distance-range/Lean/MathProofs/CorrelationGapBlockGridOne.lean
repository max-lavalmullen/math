import MathProofs.CorrelationGapBlockGridActual
namespace MathProofs.CorrelationGapBlockGridReduction
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
noncomputable section

def fullOne : Bundle (Ground 3 1) := fun _=> true
def lawOne : Law (Ground 3 1) := fun S=> (2/9)*dirac empty S+(2/9)*dirac (single (0,0)) S+
  (2/9)*dirac (single (1,0)) S+(2/9)*dirac (single (2,0)) S+(1/9)*dirac fullOne S

theorem lawOne_expect (f:Bundle (Ground 3 1)→ℝ):
    expect lawOne f=(2/9)*f empty+(2/9)*f (single (0,0))+
      (2/9)*f (single (1,0))+(2/9)*f (single (2,0))+(1/9)*f fullOne:=by
  unfold lawOne
  simp only [expect_add,expect_scale,expect_dirac]

theorem lawOne_PI:IsPI lawOne (fun _=> 1/3):=by
  constructor
  · constructor
    · intro S;unfold lawOne dirac;split_ifs <;> norm_num
    · rw [←expect_const_one,lawOne_expect];norm_num
    · rintro ⟨i,j⟩
      fin_cases i <;> fin_cases j <;> unfold marginal <;> rw [lawOne_expect] <;> norm_num [empty,single,fullOne,bit,Fin.ext_iff] <;> decide
  · rintro ⟨i,j⟩ ⟨k,l⟩ hd
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l
    all_goals first | contradiction | (unfold pairMoment;rw [lawOne_expect];norm_num [empty,single,fullOne,bit,Fin.ext_iff] <;> decide)

theorem lawOne_coverage:expect lawOne coverage=7/9:=by
  rw [lawOne_expect]
  norm_num [coverage,occupancy,Fin.prod_univ_three,Fin.sum_univ_one,empty,single,fullOne,bit]
  have E:({x ∈ ({0}:Finset (Fin 1)) | x=0}:Finset (Fin 1))={0}:=by decide
  rw [E]
  norm_num

theorem optimum_one:threeOpt 1=7/9:=by
  have E:∀i j k:ℕ,i ≤ 1→j ≤ 1→k ≤ 1→0 ≤ (Coeff.mk 0 0 0 1 3).R i j k:=by
    intro i j k hi hj hk
    interval_cases i <;> interval_cases j <;> interval_cases k <;> norm_num [Coeff.R,poly]
  have B:∀v∈threeValues 1,v ≤ 7/9:=by
    rintro v ⟨q,hq,rfl⟩
    have H:=grid_upper (L:=1) (by decide) (Coeff.mk 0 0 0 1 3) (by norm_num) E q hq
    norm_num [exactGridValue] at H
    exact H
  have M:(7/9:ℝ)∈threeValues 1:=⟨lawOne,lawOne_PI,lawOne_coverage.symm⟩
  unfold threeOpt
  exact le_antisymm (csSup_le ⟨_,M⟩ B) (le_csSup ⟨_,B⟩ M)
#print axioms optimum_one
end
end MathProofs.CorrelationGapBlockGridReduction
