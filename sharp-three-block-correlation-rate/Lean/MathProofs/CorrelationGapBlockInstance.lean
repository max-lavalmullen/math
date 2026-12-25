import MathProofs.CorrelationGapBlockAverage
import MathProofs.CorrelationGapFiniteLowMassProduct
namespace MathProofs.CorrelationGapBlock
open Finset hiding expect
open MathProofs.CorrelationGapFinite
noncomputable section
set_option maxHeartbeats 1500000

def featureSet {m l:ℕ}(j:Fin m→Fin l):Finset (Ground m l):=univ.image (fun i=>(i,j i))
theorem featureSet_card {m l:ℕ}(j:Fin m→Fin l):(featureSet j).card=m:=by
  unfold featureSet
  rw [card_image_of_injective _ (fun i k H=>congrArg Prod.fst H),card_univ,Fintype.card_fin]

theorem featureHit_eq_hit {m l:ℕ}(j:Fin m→Fin l)(S:Bundle (Ground m l)):
    featureHit j S=hit (featureSet j) S:=by
  classical
  unfold featureHit hit featureSet
  congr 1
  apply propext
  constructor
  · rintro ⟨i,H⟩
    exact ⟨(i,j i),mem_image.mpr ⟨i,mem_univ _,rfl⟩,H⟩
  · rintro ⟨a,ha,H⟩
    obtain ⟨i,_,rfl⟩:=mem_image.mp ha
    exact ⟨i,H⟩

theorem product_block_coverage {m l:ℕ}(hl:0<l)(p:ℝ):
    expect (productLaw (fun _:Ground m l=>p)) coverage=1-(1-p)^m:=by
  classical
  have lp:0<(l:ℝ):=by exact_mod_cast hl
  have H:∀ j:Fin m→Fin l,expect (productLaw (fun _:Ground m l=>p)) (featureHit j)=1-(1-p)^m:=by
    intro j
    rw [show featureHit j=hit (featureSet j) by funext S;exact featureHit_eq_hit j S]
    rw [productLaw_hit,prod_const,featureSet_card]
  rw [show coverage (m:=m) (l:=l)=(fun S=>(1/(l:ℝ)^m)*(∑ j:Fin m→Fin l,featureHit j S)) by
    funext S;rw [coverage_eq_feature_average hl];ring]
  rw [expect_fn_scale,expect_fn_sum]
  simp_rw [H]
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,Nat.cast_pow]
  field_simp [lp.ne'] <;> ring

/-- Finite-dimensional block coverage instance: unrestricted optimum is one,
product achieves g_m, and every pairwise-independent law is at most
g_m plus the exact dispersion error. -/
theorem finite_block_correlation_instance (m l:ℕ)(hm:0<m)(hl:0<l):
    let x:Ground m l→ℝ:=fun _=>1/(m:ℝ)
    let g:ℝ:=1-(1-1/(m:ℝ))^m
    let err:ℝ:=((m:ℝ)-1)^2/(2*(m:ℝ)^2*(l:ℝ))
    Admissible (coverage (m:=m) (l:=l)) ∧
    HasMarginals (blockLaw m l) x ∧ expect (blockLaw m l) coverage=1 ∧
    (∀ p:Law (Ground m l),HasMarginals p x→expect p coverage≤1) ∧
    IsPI (productLaw x) x ∧ expect (productLaw x) coverage=g ∧
    (∀ q:Law (Ground m l),IsPI q x→expect q coverage≤g+err):=by
  dsimp only
  have mp:0<(m:ℝ):=by exact_mod_cast hm
  have lp:0<(l:ℝ):=by exact_mod_cast hl
  have mx:1≤(m:ℝ):=by exact_mod_cast hm
  refine ⟨block_coverage_admissible hl,blockLaw_marginals hm,blockLaw_coverage_one hm hl,?_,?_,product_block_coverage hl _,?_⟩
  · intro p hp
    unfold expect
    calc
      _≤∑ S,p S:=sum_le_sum (fun S _=>mul_le_of_le_one_right (hp.nonneg S) (coverage_le_one hl S))
      _=1:=hp.mass
  · exact ⟨⟨productLaw_nonneg _ (fun _=>⟨by positivity,(div_le_one mp).mpr mx⟩),productLaw_mass _,
      productLaw_marginal _⟩,productLaw_pair _⟩
  · intro q hq
    have H:=pairwise_block_coverage_bound hm hl q (1/(m:ℝ)) hq
    convert H using 1 <;> field_simp [mp.ne',lp.ne'] <;> ring

#print axioms product_block_coverage
#print axioms finite_block_correlation_instance
end
end MathProofs.CorrelationGapBlock
