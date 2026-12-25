import MathProofs.CorrelationGapBlockMoments
import MathProofs.CorrelationGapBlockVariance
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul
namespace MathProofs.CorrelationGapBlock
open Finset hiding expect
open MathProofs.CorrelationGapFinite
noncomputable section
set_option maxHeartbeats 1500000

def meanOccupancy {m l:ℕ}(S:Bundle (Ground m l)):ℝ:=(∑ i:Fin m,occupancy S i)/(m:ℝ)
def spread {m l:ℕ}(S:Bundle (Ground m l)):ℝ:=∑ i:Fin m,(occupancy S i-meanOccupancy S)^2

theorem meanOccupancy_bounds {m l:ℕ}(hm:0<m)(hl:0<l)(S:Bundle (Ground m l)):
    0≤meanOccupancy S ∧ meanOccupancy S≤1:=by
  have mp:0<(m:ℝ):=by exact_mod_cast hm
  unfold meanOccupancy
  constructor
  · exact div_nonneg (sum_nonneg fun i _=>(occupancy_bounds hl S i).1) mp.le
  · apply (div_le_one mp).mpr
    calc
      _≤∑ i:Fin m,(1:ℝ):=sum_le_sum (fun i _=>(occupancy_bounds hl S i).2)
      _=_:=by simp

theorem meanOccupancy_mean {m l:ℕ}(hm:0<m)(hl:0<l)(q:Law (Ground m l))(p:ℝ)
    (hq:IsPI q (fun _=>p)):
    expect q meanOccupancy=p:=by
  have mp:0<(m:ℝ):=by exact_mod_cast hm
  unfold meanOccupancy
  simp_rw [div_eq_mul_inv,mul_comm _ (m:ℝ)⁻¹]
  rw [expect_fn_scale,expect_fn_sum]
  simp_rw [occupancy_mean hl q p hq]
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
  field_simp [mp.ne'] <;> ring

/-- Exact centered variance decomposition. -/
theorem spread_identity {m l:ℕ}(hm:0<m)(S:Bundle (Ground m l))(p:ℝ):
    spread S=(∑ i:Fin m,(occupancy S i-p)^2)-
      (∑ i:Fin m,(occupancy S i-p))^2/(m:ℝ):=by
  have mp:0<(m:ℝ):=by exact_mod_cast hm
  let c:=meanOccupancy S
  let z i:=occupancy S i-p
  have H:∑ i:Fin m,z i=(m:ℝ)*(c-p):=by
    simp [z,sum_sub_distrib,c,meanOccupancy]
    field_simp [mp.ne'] <;> ring
  have E:spread S=∑ i:Fin m,(z i-(c-p))^2:=by
    unfold spread
    apply sum_congr rfl
    intro i hi
    change (occupancy S i-c)^2=(z i-(c-p))^2
    dsimp [z]
    ring
  rw [E]
  change (∑ i:Fin m,(z i-(c-p))^2)=(∑ i:Fin m,(z i)^2)-(∑ i:Fin m,z i)^2/(m:ℝ)
  calc
    _=∑ i:Fin m,(z i^2-2*(c-p)*z i+(c-p)^2):=by
      apply sum_congr rfl
      intro i hi
      ring
    _= _:=by
      rw [sum_add_distrib,sum_sub_distrib,←mul_sum,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,H]
      field_simp [mp.ne'] <;> ring

/-- Pairwise independence determines the exact expected dispersion of
block occupancy, including the subtraction of the sample-mean variance. -/
theorem expected_spread {m l:ℕ}(hm:0<m)(hl:0<l)(q:Law (Ground m l))(p:ℝ)
    (hq:IsPI q (fun _=>p)):
    expect q spread=((m:ℝ)-1)*p*(1-p)/(l:ℝ):=by
  have mp:0<(m:ℝ):=by exact_mod_cast hm
  let V:=p*(1-p)/(l:ℝ)
  have E1:expect q (fun S=>∑ i:Fin m,(occupancy S i-p)^2)=(m:ℝ)*V:=by
    rw [expect_fn_sum]
    simp_rw [pow_two,occupancy_covariance hl q p hq]
    rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] <;> simp [V]
  have E2:expect q (fun S=>(∑ i:Fin m,(occupancy S i-p))^2)=(m:ℝ)*V:=by
    rw [show (fun S=>(∑ i:Fin m,(occupancy S i-p))^2)=
        (fun S=>∑ i:Fin m,∑ k:Fin m,(occupancy S i-p)*(occupancy S k-p)) by
      funext S;rw [pow_two,sum_mul];simp_rw [mul_sum]]
    rw [expect_fn_sum]
    simp_rw [expect_fn_sum,occupancy_covariance hl q p hq]
    simp [V]
    <;> ring
  have F:spread (m:=m) (l:=l)=(fun S=>(∑ i:Fin m,(occupancy S i-p)^2)-
      (1/(m:ℝ))*(∑ i:Fin m,(occupancy S i-p))^2):=by
    funext S
    rw [spread_identity hm S p]
    ring
  rw [F,expect_fn_sub,expect_fn_scale,E1,E2]
  dsimp [V]
  field_simp [mp.ne'] <;> ring

/-- Nonasymptotic block-coverage upper bound. Only the exact first and
second moments of the underlying bits are used. -/
theorem pairwise_block_coverage_bound {m l:ℕ}(hm:0<m)(hl:0<l)(q:Law (Ground m l))(p:ℝ)
    (hq:IsPI q (fun _=>p)):
    expect q coverage≤1-(1-p)^m+((m:ℝ)-1)*p*(1-p)/(2*(l:ℝ)):=by
  have H:∀ S:Bundle (Ground m l),coverage S≤1-(1-meanOccupancy S)^m+spread S/2:=by
    intro S
    have B:=meanOccupancy_bounds hm hl S
    have mass:∑ i:Fin m,occupancy S i=((univ:Finset (Fin m)).card:ℝ)*meanOccupancy S:=by
      have mp:0<(m:ℝ):=by exact_mod_cast hm
      unfold meanOccupancy
      rw [card_univ,Fintype.card_fin]
      field_simp [mp.ne']
    have T:=product_variance_lower (univ:Finset (Fin m)) (occupancy S) (meanOccupancy S) B.1 B.2
      (fun i _=>occupancy_bounds hl S i) mass
    rw [card_univ,Fintype.card_fin] at T
    unfold coverage spread
    linarith
  have E:expect q coverage≤expect q (fun S=>1-(1-meanOccupancy S)^m+(1/2)*spread S):=by
    unfold expect
    apply sum_le_sum
    intro S _
    apply mul_le_mul_of_nonneg_left _ (hq.nonneg S)
    linarith only [H S]
  have J:(1-p)^m≤expect q (fun S=>(1-meanOccupancy S)^m):=by
    have T: (∑ S:Bundle (Ground m l),q S*(1-meanOccupancy S))=1-p:=by
      change expect q (fun S=>1-meanOccupancy S)=1-p
      rw [expect_fn_sub,expect_fn_const q _ hq.toHasMarginals,meanOccupancy_mean hm hl q p hq]
    rw [←T]
    exact (convexOn_pow (𝕜:=ℝ) m).map_sum_le (fun S _=>hq.nonneg S) hq.mass
      (fun S _=>sub_nonneg.mpr (meanOccupancy_bounds hm hl S).2)
  rw [expect_fn_add,expect_fn_sub,expect_fn_const q _ hq.toHasMarginals,expect_fn_scale,
     expected_spread hm hl q p hq] at E
  have Eeq:(1/2:ℝ)*(((m:ℝ)-1)*p*(1-p)/(l:ℝ))=((m:ℝ)-1)*p*(1-p)/(2*(l:ℝ)):=by ring
  linarith only [E,J,Eeq]

#print axioms meanOccupancy_mean
#print axioms spread_identity
#print axioms expected_spread
#print axioms pairwise_block_coverage_bound
end
end MathProofs.CorrelationGapBlock
