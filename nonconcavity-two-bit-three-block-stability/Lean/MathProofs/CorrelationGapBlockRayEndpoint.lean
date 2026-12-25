import MathProofs.CorrelationGapBlockSharpTVRay
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open Matrix
open Finset hiding expect
noncomputable section

/-- A positive bottleneck direction and cross-product inequalities determine the
entire feasible parameter interval, even when other directions are nonpositive. -/
theorem ray_parameter_interval {ι:Type*} (w a:ι→ℝ) (j:ι)
    (Hw:∀i,0≤w i) (Hj:0<a j)
    (H:∀i,w j*a i≤w i*a j) (t:ℝ):
    (0≤t ∧ ∀i,0≤w i-t*a i) ↔ 0≤t ∧ t≤w j/a j := by
  constructor
  · rintro ⟨ht,htw⟩
    exact ⟨ht,(le_div_iff₀ Hj).mpr (by linarith [htw j])⟩
  · rintro ⟨ht,htmax⟩
    refine ⟨ht,fun i=>?_⟩
    by_cases hai:0≤a i
    · have h1: t*a i≤(w j/a j)*a i:=mul_le_mul_of_nonneg_right htmax hai
      have h2:(w j/a j)*a i≤w i:=by
        rw [div_mul_eq_mul_div]
        exact (div_le_iff₀ Hj).mpr (H i)
      linarith
    · have h1:t*a i≤0:=mul_nonpos_of_nonneg_of_nonpos ht (le_of_not_ge hai)
      linarith [Hw i]

/-- Every endpoint is realized at the actual law level, not just as a formal
mixture on count types. -/
theorem ray_endpoint_realized {L:ℕ}(hL:1<L)
    (c:Fin 4→SortedGrid L)(inj:Function.Injective c)(hdet:(gridMatrix c).det≠0)
    (w:Fin 4→ℝ)(W:Matrix.vecMul w (gridMatrix c)=momentVector L)
    (v:SortedGrid L)(out:∀i,v≠c i)(j:Fin 4)
    (Hw:∀i,0≤w i)(Hj:0<gridCoordinate c v j)
    (H:∀i,w j*gridCoordinate c v i≤w i*gridCoordinate c v j):
    ∃q:Law (Ground 3 L),IsPI q (fun _=>1/3)∧
      gridProb q=perturbMass c w (gridCoordinate c) v (w j/gridCoordinate c v j):=by
  let t:=w j/gridCoordinate c v j
  have E:(0≤t ∧ ∀i,0≤w i-t*gridCoordinate c v i):=
    (ray_parameter_interval w (gridCoordinate c v) j Hw Hj H t).mpr
      ⟨div_nonneg (Hw j) Hj.le,le_rfl⟩
  exact ray_realizable hL c inj hdet w W v out t E.1 E.2

/-- Clearing the common positive mass and determinant preserves every
bottleneck comparison, allowing integer-polynomial certificates. -/
theorem ray_raw_bottleneck {ι:Type*} (w a R N:ι→ℝ) (M D:ℝ)
    (hM:0<M)(hD:0<D)(j:ι)
    (hw:∀i,R i=M*w i)(ha:∀i,N i=D*a i)
    (hj:0<N j)(hcross:∀i,R j*N i≤R i*N j):
    0<a j ∧ (∀i,w j*a i≤w i*a j) := by
  constructor
  · rw [ha] at hj
    exact pos_of_mul_pos_right hj hD.le
  · intro i
    have H:=hcross i
    rw [hw j,hw i,ha i,ha j] at H
    have E:M*D*(w j*a i)≤M*D*(w i*a j):=by
      convert H using 1 <;> ring
    exact (mul_le_mul_left (mul_pos hM hD)).mp E

#print axioms ray_raw_bottleneck
#print axioms ray_parameter_interval
#print axioms ray_endpoint_realized
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly
