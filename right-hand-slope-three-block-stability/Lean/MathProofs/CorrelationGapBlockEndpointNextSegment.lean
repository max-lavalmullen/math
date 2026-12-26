import MathProofs.CorrelationGapBlockEndpointCertificate
import MathProofs.CorrelationGapBlockEndpointSmallStep
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Matrix
open Finset hiding expect
noncomputable section
set_option maxHeartbeats 1500000

/-- Sufficient conditions for an exact affine right-neighborhood of a
sharp equality endpoint. The signed dual upper certificate and the
two-point witness use the same slope and intercept. -/
theorem signed_grid_next_segment {L:ℕ}(hL:1<L)
    (c:Fin 4→SortedGrid L)(inj:Function.Injective c)(hdet:0<(gridMatrix c).det)
    (w:Fin 4→ℝ)(W:Matrix.vecMul w (gridMatrix c)=momentVector L)
    (z:Coeff)(he:0<z.e)(opt:threeOpt L=exactGridValue L z)
    (Z:∀i,gridCost z (c i)=0)(j:Fin 4)
    (γ β k:ℝ)(hβ:0≤β)
    (B:∀σ:Fin 4→Bool,
        (∀x,(∀i,x≠c i)→signedReward c (gridCoordinate c) (fun i=>signReal (σ i)) x≤
          γ*gridResidual z x+β*gridCoordinate c x j)∨
        (∀x,(∀i,x≠c i)→signedReward c (gridCoordinate c) (fun i=>signReal (σ i)) x≤
          k*gridResidual z x))
    (v u:SortedGrid L)(T:ℝ)(hT:0<T)
    (ha:0<gridCoordinate c v j)
    (Hj:w j=T*gridCoordinate c v j)
    (Hs:∀i,i≠j→0<w i-T*gridCoordinate c v i)
    (σ:Fin 4→Bool)
    (Hv:signedReward c (gridCoordinate c) (fun i=>signReal (σ i)) v=
      γ*gridResidual z v+β*gridCoordinate c v j)
    (Hu:signedReward c (gridCoordinate c) (fun i=>signReal (σ i)) u=
      γ*gridResidual z u+β*gridCoordinate c u j)
    (hδ:0<gridResidual z u-gridResidual z v*(gridCoordinate c u j/gridCoordinate c v j))
    (strict:k*(T*gridResidual z v)<γ*(T*gridResidual z v)+β*w j):
    ∃ε:ℝ,0<ε∧∀ G:ℝ,T*gridResidual z v≤G→G≤T*gridResidual z v+ε→
      (∀q:Law (Ground 3 L),IsPI q (fun _=>1/3)→
        z.e*(L:ℝ)^3*(threeOpt L-expect q coverage)=G→
        tvDistance (gridProb q) (basisMass c w)≤γ*G+β*w j)∧
      ∃q:Law (Ground 3 L),IsPI q (fun _=>1/3)∧
        z.e*(L:ℝ)^3*(threeOpt L-expect q coverage)=G∧
        tvDistance (gridProb q) (basisMass c w)=γ*G+β*w j:=by
  let a:=gridCoordinate c v
  let b:=gridCoordinate c u
  let pv:=gridResidual z v
  let pu:=gridResidual z u
  let d:=b j/a j
  let δ:=pu-pv*d
  let G0:=T*pv
  have δp:0<δ:=hδ
  obtain ⟨η,hη,Hη⟩:=twoRay_small_step w a b j T hT ha Hj Hs
  let m:=γ*G0+β*w j-k*G0
  have mp:0<m:=sub_pos.mpr strict
  let ε:=min (η*δ) (m/(1+|k-γ|))
  have ep:0<ε:=lt_min (mul_pos hη δp) (div_pos mp (by positivity))
  refine ⟨ε,ep,?_⟩
  intro G hG hG'
  change G0≤G at hG
  change G≤G0+ε at hG'
  have rpos:0≤G-G0:=sub_nonneg.mpr hG
  have near:k*G≤γ*G+β*w j:=by
    have H:G-G0≤m/(1+|k-γ|):=(sub_le_iff_le_add'.2 hG').trans (min_le_right _ _)
    have E: (G-G0)*(1+|k-γ|)≤m:=(le_div_iff₀ (by positivity)).mp H
    have C:=mul_le_mul_of_nonneg_right (le_abs_self (k-γ)) rpos
    dsimp [m] at E
    nlinarith only [E,C,rpos]
  have up:∀q:Law (Ground 3 L),IsPI q (fun _=>1/3)→
      z.e*(L:ℝ)^3*(threeOpt L-expect q coverage)=G→
      tvDistance (gridProb q) (basisMass c w)≤γ*G+β*w j:=by
    intro q hq h
    have H:=signed_grid_local_envelope hL c inj hdet w W z he opt Z j γ β k hβ B q hq (by rw [h];exact near)
    rw [h] at H
    exact H
  refine ⟨up,?_⟩
  let r:ℝ:=(G-G0)/δ
  let t:ℝ:=T-r*d
  have hr:0≤r:=div_nonneg rpos δp.le
  have hr':r≤η:=by
    apply (div_le_iff₀ δp).mpr
    exact (sub_le_iff_le_add'.2 hG').trans (min_le_left _ _)
  have feas:=Hη r hr hr'
  change 0≤t∧∀i,0≤w i-t*a i-r*b i at feas
  obtain ⟨q,hq,E,H⟩:=signed_grid_twoRay_witness hL c inj hdet w W z he opt Z v u t r feas.1 hr feas.2 σ
  have GE:z.e*(L:ℝ)^3*(threeOpt L-expect q coverage)=G:=by
    rw [E]
    change t*pv+r*pu=G
    have R:r*δ=G-G0:=div_mul_cancel₀ _ δp.ne'
    change r*(pu-pv*d)=G-T*pv at R
    dsimp [t]
    nlinarith only [R]
  refine ⟨q,hq,GE,le_antisymm (up q hq GE) ?_⟩
  rw [Hv,Hu] at H
  have S:t*gridCoordinate c v j+r*gridCoordinate c u j=w j:=by
    change t*a j+r*b j=w j
    rw [Hj]
    change t*a j+r*b j=T*a j
    dsimp [t,d]
    field_simp [ha.ne'] <;> ring
  have X:t*gridResidual z v+r*gridResidual z u=G:=E.symm.trans GE
  nlinarith only [H, congrArg (fun x:ℝ=>β*x) S,congrArg (fun x:ℝ=>γ*x) X]

/-- Equal polynomial evaluations certified without needing trailing-zero
list equality. -/
theorem equal_eval_of_coeffs (a b:ZP)(n:ℝ)(hn:0≤n)
    (H:nonneg (sub a b)=true)(H':nonneg (sub b a)=true):
    evaluate a n=evaluate b n:=by
  have E:=evaluate_nonneg _ n hn H
  have F:=evaluate_nonneg _ n hn H'
  rw [eval_sub] at E F
  linarith

#print axioms equal_eval_of_coeffs
#print axioms signed_grid_next_segment
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly
