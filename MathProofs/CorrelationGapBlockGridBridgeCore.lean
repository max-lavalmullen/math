import MathProofs.CorrelationGapBlockGridActual
namespace MathProofs.CorrelationGapBlockGridReduction
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockThreeExactDual
open MathProofs.CorrelationGapBlockThreeLattice
open Finset hiding expect
noncomputable section
set_option maxHeartbeats 1500000
theorem old_residual_zero_arbitrary_mass (u:Fin 21)(n:ℕ)(w:Fin 4→ℝ)
    (hd:determinant (periodR u) (periodT u n) (periodDelta u)≠0):
    expect (countOrbitLaw (L:=periodSize u n) (exactCounts u n) w)
      (fun S=>residual (periodR u) (periodT u n) (periodDelta u) (fun i=>centeredOcc S i))=0:=by
  unfold countOrbitLaw
  rw [mixture_expect]
  apply Finset.sum_eq_zero
  intro v _
  rw [orbit_expect_const]
  · have E:∀i,centeredOcc (countOrbitSeed (L:=periodSize u n) (exactCounts u n) v) i=
        secondCenter (periodR u) (periodT u n) (a (periodT u n) (periodDelta u)) v.1 (i+v.2):=by
      intro i
      change centeredOcc (exactSeed u n v) i=_
      unfold centeredOcc
      rw [exactSeed_occupancy u n v i]
      ring
    simp_rw [E]
    have C:=residual_cyclic (periodR u) (periodT u n) (periodDelta u)
      (secondCenter (periodR u) (periodT u n) (a (periodT u n) (periodDelta u)) v.1) v.2
    rw [residual_center_zero _ _ _ hd] at C
    rw [C,mul_zero]
  · intro σ
    unfold centeredOcc
    simp_rw [occupancy_relabel]
theorem old_value_from_mass (u:Fin 21)(n:ℕ)(z:Coeff)(w:Fin 4→ℝ)(W:ℝ)
    (he:0<z.e)
    (hd:determinant (periodR u) (periodT u n) (periodDelta u)≠0)
    (H:RawMassCert (periodSize u n) (exactCounts u n) w W)
    (hz:∀v,z.R (exactCounts u n v 0) (exactCounts u n v 1) (exactCounts u n v 2)=0):
    exactValue u n=exactGridValue (periodSize u n) z:=by
  let L:=periodSize u n
  let q:=countOrbitLaw (L:=L) (exactCounts u n) (fun v=>w v/W)
  have Lp:0<L:=by have T:=H.size;omega
  have hq:IsPI q (fun _=>1/3):=normalized_mass_PI H
  have E:=countOrbit_residual_zero Lp z (exactCounts u n) H.count_le (fun v=>w v/W) hz
  change expect q _=0 at E
  rw [rawResidual_expect Lp z q hq] at E
  have K:0<z.e*(L:ℝ)^3:=by positivity
  have Eq:expect q coverage=exactGridValue L z:=by
    unfold exactGridValue
    have V:expect q coverage-2/3=(z.a+z.b*L+z.c*((L:ℝ)^2+2*L)/3+z.d*(L:ℝ)^2/3)/(z.e*(L:ℝ)^3):=by
      apply (eq_div_iff K.ne').2
      nlinarith only [E]
    linarith only [V]
  have F:=old_residual_zero_arbitrary_mass u n (fun v=>w v/W) hd
  change expect q _=0 at F
  rw [exact_residual_expect u n q hq] at F
  linarith only [F,Eq]
#print axioms old_value_from_mass
end
end MathProofs.CorrelationGapBlockGridReduction
