import MathProofs.CorrelationGapBlockSharpTVRay
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open Matrix
open Finset hiding expect
noncomputable section
set_option maxHeartbeats 1500000

def offRayMass {L:ℕ}(c:Fin 4→SortedGrid L)(v:SortedGrid L)(p:SortedGrid L→ℝ):ℝ:=
  ∑x,if x=v∨∃i,x=c i then 0 else p x

theorem cramer_defect_bound {L:ℕ}(hL:1<L)(z:Coeff)(he:0<z.e)
    (opt:threeOpt L=exactGridValue L z)
    (c:Fin 4→SortedGrid L)(inj:Function.Injective c)(hdet:0<(gridMatrix c).det)
    (w:Fin 4→ℝ)(W:Matrix.vecMul w (gridMatrix c)=momentVector L)
    (Z:∀i,gridCost z (c i)=0)
    (v:SortedGrid L)(vp:0<gridResidual z v)
    (B:∀x,(∀i,x≠c i)→gridResidual z v*gridNormNumerator c x≤gridNormNumerator c v*gridResidual z x)
    (strictB:∀x,(∀i,x≠c i)→x≠v→
        1≤gridNormNumerator c v*gridResidual z x-gridResidual z v*gridNormNumerator c x)
    (q:Law (Ground 3 L))(hq:IsPI q (fun _=>1/3)):
    let K:=z.e*(L:ℝ)^3*gridNormNumerator c v/(2*(gridMatrix c).det*gridResidual z v)
    offRayMass c v (gridProb q) ≤
      2*(gridMatrix c).det*gridResidual z v*
      (K*(threeOpt L-expect q coverage)-tvDistance (gridProb q) (basisMass c w)):=by
  let K:=z.e*(L:ℝ)^3*gridNormNumerator c v/(2*(gridMatrix c).det*gridResidual z v)
  let d:ℝ:=2*(gridMatrix c).det*gridResidual z v
  have dp:0<d:=by unfold d;positivity
  have Lp:0<(L:ℝ):=by exact_mod_cast (show 0<L from by omega)
  have cancelCost (x:SortedGrid L):K*gridCost z x=
      gridNormNumerator c v*gridResidual z x/d:=by
    unfold K d
    change (z.e*(L:ℝ)^3)*gridNormNumerator c v/(2*(gridMatrix c).det*gridResidual z v)*
        (gridResidual z x/(z.e*(L:ℝ)^3))=_
    field_simp [he.ne',Lp.ne',hdet.ne',vp.ne'] <;> ring
  let p:=gridProb q
  let α:=gridCoordinate c
  have pn:∀x,0≤p x:=gridProb_nonneg q hq
  have A:∀i,α (c i)=basisCoord i:=gridCoordinate_basis c hdet.ne'
  have M:∀i,w i=∑x,p x*α x i:=
    (grid_coordinate_moment_relation c hdet.ne' p w W).mp
       (gridProb_has_moments (by omega:0<L) q hq)
  have TV:tvDistance p (basisMass c w)≤(∑x,p x*dirNorm c α x)/2:=by
    unfold tvDistance
    simp_rw [direction_reconstruct c α p w M]
    have H:∑x,|∑v,p v*direction c α v x|≤∑x,∑v,p v*|direction c α v x|:=by
      apply sum_le_sum
      intro x _
      simpa [abs_mul,abs_of_nonneg (pn _)] using (Finset.abs_sum_le_sum_abs (fun v=>p v*direction c α v x) Finset.univ)
    rw [sum_comm] at H
    simp_rw [←mul_sum] at H
    exact div_le_div_of_nonneg_right H (by norm_num)
  have A':∀x,(∀i,x≠c i)→(1+∑i,|α x i|)/2≤K*gridCost z x:=by
    intro x hx
    have H:=B x hx
    rw [gridNormNumerator_eq c hdet x] at H
    rw [cancelCost]
    apply (le_div_iff₀ dp).2
    unfold d
    change _≤_
    nlinarith only [H]
  have C':∀x,(∀i,x≠c i)→x≠v→
      1≤d*(K*gridCost z x-(1+∑i,|α x i|)/2):=by
    intro x hx hv
    have H:=strictB x hx hv
    rw [gridNormNumerator_eq c hdet x] at H
    rw [cancelCost,mul_sub,mul_div_cancel₀ _ dp.ne']
    unfold d
    change _≤_
    nlinarith only [H]
  have P:∀x,(if x=v∨∃i,x=c i then 0 else p x)≤
      d*(K*(p x*gridCost z x)-p x*dirNorm c α x/2):=by
    intro x
    by_cases H:∃i,x=c i
    · obtain ⟨i,rfl⟩:=H
      rw [if_pos (Or.inr ⟨i,rfl⟩),Z i]
      unfold dirNorm
      simp [direction_basis_zero c α A]
    · have hx:∀i,x≠c i:=fun i h=>H ⟨i,h⟩
      unfold dirNorm
      rw [direction_norm_outside c inj α x hx]
      by_cases hv:x=v
      · rw [if_pos (Or.inl hv)]
        have V:=mul_nonneg dp.le (mul_nonneg (pn x) (sub_nonneg.mpr (A' x hx)))
        nlinarith only [V]
      · rw [if_neg (fun E=>E.elim hv H)]
        have V:=mul_le_mul_of_nonneg_left (C' x hx hv) (pn x)
        nlinarith only [V]
  have Q:(∑x,if x=v∨∃i,x=c i then 0 else p x)≤
      ∑x,d*(K*(p x*gridCost z x)-p x*dirNorm c α x/2):=
    sum_le_sum (fun x _=>P x)
  have D:∑x,d*(K*(p x*gridCost z x)-p x*dirNorm c α x/2)=
      d*(K*(∑x,p x*gridCost z x)-(∑x,p x*dirNorm c α x)/2):=by
    rw [←mul_sum,sum_sub_distrib,←mul_sum,←sum_div]
  rw [D] at Q
  have R:=gridCost_gap (by omega:0<L) z he q hq
  change (∑x,p x*gridCost z x)=_ at R
  rw [←opt] at R
  change offRayMass c v p ≤ d*(K*(threeOpt L-expect q coverage)-tvDistance p (basisMass c w))
  unfold offRayMass
  rw [R] at Q
  have U:=mul_le_mul_of_nonneg_left TV dp.le
  nlinarith only [U,Q]
#print axioms cramer_defect_bound
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly
