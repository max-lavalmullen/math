import MathProofs.CorrelationGapTwoSureAffineBernoulliVariance
namespace MathProofs.TwoSureAffineEnvelope
open Finset MeasureTheory intervalIntegral Set
noncomputable section
set_option maxHeartbeats 0

theorem bern_mesh_abs (as:List ℝ)(p e:ℝ)(p0:0 ≤ p)(p1:p ≤ 1)(e0:0 ≤ e)
    (A:∀a∈as,0 ≤ a ∧ a≤e):
    bernAvg p as (fun x=>|x-p*as.sum|) ≤ Real.sqrt (e*as.sum)/2:=by
  have B:∀a∈as,0 ≤ a:=fun a ha=>(A a ha).1
  have s0:0 ≤ as.sum:=List.sum_nonneg B
  have V0:0 ≤ p*(1-p):=mul_nonneg p0 (sub_nonneg.mpr p1)
  have V1:p*(1-p)≤1/4:=by nlinarith [sq_nonneg (p-1/2)]
  have S0:0≤sumSquares as:=by
    unfold sumSquares
    apply List.sum_nonneg
    intro x hx
    obtain ⟨y,_,rfl⟩:=List.mem_map.mp hx
    positivity
  have V:p*(1-p)*sumSquares as≤e*as.sum/4:=by
    calc
      _≤(1/4:ℝ)*sumSquares as:=mul_le_mul_of_nonneg_right V1 S0
      _≤(1/4:ℝ)*(e*as.sum):=mul_le_mul_of_nonneg_left (sumSquares_bound as e A) (by norm_num)
      _=_:=by ring
  let δ:=Real.sqrt (e*as.sum)/2
  have δ0:0≤δ:=by dsimp [δ];positivity
  have E:δ^2=e*as.sum/4:=by
    dsimp [δ]
    rw [div_pow,Real.sq_sqrt (mul_nonneg e0 s0)]
    ring
  by_cases H:0<δ
  · have K:=bern_abs_bound as p δ p0 p1 H B
    have T: p*(1-p)*sumSquares as ≤ δ^2:=by linarith only [V,E]
    have U:=div_le_div_of_nonneg_right T (show 0≤2*δ by positivity)
    have I:δ^2/(2*δ)=δ/2:=by field_simp [ne_of_gt H] <;> ring
    rw [I] at U
    change bernAvg p as (fun x=>|x-p*as.sum|)≤δ
    linarith only [K,U]
  · have Z:δ=0:=le_antisymm (le_of_not_gt H) δ0
    have T:p*(1-p)*sumSquares as=0:=by
      have T0:=mul_nonneg V0 S0
      rw [Z] at E
      norm_num at E
      linarith only [V,E,T0]
    rw [show Real.sqrt (e*as.sum)/2=δ by rfl,Z]
    by_contra! P
    have K:=bern_abs_bound as p (bernAvg p as (fun x=>|x-p*as.sum|)) p0 p1 P B
    rw [T,zero_div,zero_add] at K
    linarith only [P,K]

theorem bern_lipschitz_deviation (as:List ℝ)(p:ℝ)(p0:0 ≤ p)(p1:p≤1)
    (A:∀a∈as,0≤a)(f:ℝ→ℝ)
    (L:∀x y, x∈Icc (0:ℝ) as.sum → y∈Icc (0:ℝ) as.sum → |f x-f y|≤|x-y|):
    |bernAvg p as f-f (p*as.sum)|≤bernAvg p as (fun x=>|x-p*as.sum|):=by
  have S0:0≤as.sum:=List.sum_nonneg A
  have m:p*as.sum ∈ Icc (0:ℝ) as.sum:=by
    exact ⟨mul_nonneg p0 S0,by nlinarith [mul_nonneg S0 (sub_nonneg.mpr p1)]⟩
  have ML:∀x∈Icc (0:ℝ) as.sum,f (p*as.sum)-|x-p*as.sum|≤f x:=by
    intro x hx
    have E:=L x (p*as.sum) hx m
    linarith only [(abs_le.mp E).1]
  have MU:∀x∈Icc (0:ℝ) as.sum,f x≤f (p*as.sum)+|x-p*as.sum|:=by
    intro x hx
    have E:=L x (p*as.sum) hx m
    linarith only [(abs_le.mp E).2]
  have X:=bern_mono as p p0 p1 A _ _ ML
  have Y:=bern_mono as p p0 p1 A _ _ MU
  have E1:(fun x=>f (p*as.sum)-|x-p*as.sum|)=(fun x=>1*f (p*as.sum)+(-1)*|x-p*as.sum|):=by funext x;ring
  have E2:(fun x=>f (p*as.sum)+|x-p*as.sum|)=(fun x=>1*f (p*as.sum)+1*|x-p*as.sum|):=by funext x;ring
  rw [E1,bern_linear,bern_constant] at X
  rw [E2,bern_linear,bern_constant] at Y
  exact abs_le.mpr ⟨by linarith only [X],by linarith only [Y]⟩

theorem bern_mesh_test (as:List ℝ)(p e:ℝ)(p0:0 ≤ p)(p1:p≤1)(e0:0≤e)
    (A:∀a∈as,0≤a ∧ a≤e)(f:ℝ→ℝ)
    (L:∀x y, x∈Icc (0:ℝ) as.sum → y∈Icc (0:ℝ) as.sum → |f x-f y|≤|x-y|):
    |bernAvg p as f-f (p*as.sum)|≤Real.sqrt (e*as.sum)/2:=
  (bern_lipschitz_deviation as p p0 p1 (fun a ha=>(A a ha).1) f L).trans
    (bern_mesh_abs as p e p0 p1 e0 A)

#print axioms bern_mesh_abs
#print axioms bern_lipschitz_deviation
#print axioms bern_mesh_test
end
end MathProofs.TwoSureAffineEnvelope
