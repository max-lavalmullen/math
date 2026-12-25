import MathProofs.CorrelationGapBlockEndpointSigned
import MathProofs.CorrelationGapBlockCertificateCompare
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly
open Matrix
open Finset
noncomputable section
set_option maxHeartbeats 1500000

def pEndpointCoeff (p:PCoeff)(A:Fin 4→Fin 4→ZP)(g b d:ZP)(σ:Fin 4→Bool)(j:Fin 4):PCoeff:=
  ⟨add (sub (mul g p.a) (mul d (pSignedCoeff A σ 0))) (mul b (pCramer A (pUnit 0) j)),
   add (sub (mul g p.b) (mul d (pSignedCoeff A σ 1))) (mul b (pCramer A (pUnit 1) j)),
   add (sub (mul g p.c) (mul d (pSignedCoeff A σ 2))) (mul b (pCramer A (pUnit 2) j)),
   add (sub (mul g p.d) (mul d (pSignedCoeff A σ 3))) (mul b (pCramer A (pUnit 3) j)),
   mul g p.e⟩

theorem cramer_coordinate_decomp (M:Matrix (Fin 4) (Fin 4) ℝ)(v:Fin 4→ℝ)(j:Fin 4):
    Matrix.cramer Mᵀ v j=∑k,v k*Matrix.cramer Mᵀ (Pi.single k 1) j:=by
  have E:v=∑k,v k • (Pi.single k (1:ℝ) : Fin 4→ℝ):=by
    funext j
    simp [Finset.sum_apply,Pi.single_apply,smul_eq_mul]
  conv_lhs => rw [E]
  simp_rw [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

theorem eval_pEndpointCoeff (p:PCoeff)(A:Fin 4→Fin 4→ZP)(g b d:ZP)(σ:Fin 4→Bool)(j:Fin 4)(n x y z:ℝ):
    (evalCoeff (pEndpointCoeff p A g b d σ j) n).R x y z=
      evaluate g n*(evalCoeff p n).R x y z-
        evaluate d n*((evalMat A n).det+
          ∑v,signReal (σ v)*Matrix.cramer (evalMat A n)ᵀ
            ![1,x+y+z,x^2+y^2+z^2,x*y+y*z+z*x] v)+
        evaluate b n*Matrix.cramer (evalMat A n)ᵀ
          ![1,x+y+z,x^2+y^2+z^2,x*y+y*z+z*x] j:=by
  rw [signed_linear_decomp,cramer_coordinate_decomp]
  simp [pEndpointCoeff,evalCoeff,Coeff.R,poly,eval_sub,eval_add,eval_mul,eval_pSignedCoeff,eval_pCramer,eval_pUnit,Fin.sum_univ_succ]
  ring

open MathProofs.CorrelationGapBlockGridReduction
theorem endpoint_cert_to_reward {L:ℕ}(c:Fin 4→SortedGrid L)(x:SortedGrid L)
    (out:∀i,x≠c i)(detpos:0<(gridMatrix c).det)
    (p:PCoeff)(A:Fin 4→Fin 4→ZP)(g b d:ZP)(σ:Fin 4→Bool)(j:Fin 4)(n:ℝ)
    (matrixEq:evalMat A n=gridMatrix c)(γ β:ℝ)
    (hd:0<evaluate d n)
    (hg:evaluate g n=2*(gridMatrix c).det*evaluate d n*γ)
    (hb:evaluate b n=2*evaluate d n*β)
    (H:0≤(evalCoeff (pEndpointCoeff p A g b d σ j) n).R (toTriple x).1
      (toTriple x).2.1 (toTriple x).2.2):
    signedReward c (gridCoordinate c) (fun i=>signReal (σ i)) x≤
      γ*gridResidual (evalCoeff p n) x+β*gridCoordinate c x j:=by
  rw [eval_pEndpointCoeff,matrixEq,hg,hb] at H
  change 0≤2*(gridMatrix c).det*evaluate d n*γ*gridResidual (evalCoeff p n) x-
    evaluate d n*((gridMatrix c).det+∑v,signReal (σ v)*gridNumerator c x v)+
      2*evaluate d n*β*gridNumerator c x j at H
  simp_rw [gridNumerator_eq c detpos.ne',show ∀i,signReal (σ i)*((gridMatrix c).det*gridCoordinate c x i)=
        (gridMatrix c).det*(signReal (σ i)*gridCoordinate c x i) by intro i;ring,←mul_sum] at H
  rw [signedReward,if_neg (fun E=>E.elim (fun i h=>out i h))]
  have P:0<2*(gridMatrix c).det*evaluate d n:=by positivity
  apply (mul_le_mul_left P).mp
  nlinarith only [H]

open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite

/-- Transport the signed polynomial inequalities to the actual sorted-count
probability law; here the cost is the integer-scaled objective gap. -/
theorem signed_grid_local_envelope {L:ℕ}(hL:1<L)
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
    (q:Law (Ground 3 L))(hq:IsPI q (fun _=>1/3))
    (near:k*(z.e*(L:ℝ)^3*(threeOpt L-expect q coverage))≤
      γ*(z.e*(L:ℝ)^3*(threeOpt L-expect q coverage))+β*w j):
    tvDistance (gridProb q) (basisMass c w)≤
      γ*(z.e*(L:ℝ)^3*(threeOpt L-expect q coverage))+β*w j:=by
  let p:=gridProb q
  have P:∀x,0≤p x:=gridProb_nonneg q hq
  have A:∀i,gridCoordinate c (c i)=basisCoord i:=gridCoordinate_basis c hdet.ne'
  have M:∀i,w i=∑x,p x*gridCoordinate c x i:=
    (grid_coordinate_moment_relation c hdet.ne' p w W).mp
      (gridProb_has_moments (by omega:0<L) q hq)
  have Hp:0<(L:ℝ):=by exact_mod_cast (show 0<L from by omega)
  have S:0<z.e*(L:ℝ)^3:=by positivity
  have E:∀x:SortedGrid L,gridResidual z x=(z.e*(L:ℝ)^3)*gridCost z x:=by
    intro x
    unfold gridCost gridResidual
    field_simp [S.ne']
  have gap:∑x,p x*gridResidual z x=z.e*(L:ℝ)^3*(threeOpt L-expect q coverage):=by
    simp_rw [E,show ∀x,p x*((z.e*(L:ℝ)^3)*gridCost z x)=
      (z.e*(L:ℝ)^3)*(p x*gridCost z x) by intros;ring,←mul_sum]
    rw [opt]
    congr 1
    exact gridCost_gap (by omega:0<L) z he q hq
  have F:∀σ:Fin 4→ℝ,(∀i,σ i=1∨σ i= -1)→
        (∀x,(∀i,x≠c i)→signedReward c (gridCoordinate c) σ x≤γ*gridResidual z x+β*gridCoordinate c x j)∨
        (∀x,(∀i,x≠c i)→signedReward c (gridCoordinate c) σ x≤k*gridResidual z x):=by
    intro σ ss
    classical
    let τ:Fin 4→Bool:=fun i=>decide (σ i=1)
    have H:σ=(fun i=>signReal (τ i)):=by
      funext i
      rcases ss i with h|h <;> simp [τ,signReal,h]
    rw [H]
    exact B τ
  rw [←gap] at near ⊢
  exact signed_local_envelope c inj (gridCoordinate c) p w P A M (gridResidual z)
    (by intro i;rw [E,Z i,mul_zero]) j γ β k hβ F near

/-- A feasible two-point perturbation saturating one signed supporting line
attains that line on its objective gap. This lower certificate combines
with the preceding upper certificate without requiring differentiability. -/
theorem signed_grid_twoRay_witness {L:ℕ}(hL:1<L)
    (c:Fin 4→SortedGrid L)(inj:Function.Injective c)(hdet:0<(gridMatrix c).det)
    (w:Fin 4→ℝ)(W:Matrix.vecMul w (gridMatrix c)=momentVector L)
    (z:Coeff)(he:0<z.e)(opt:threeOpt L=exactGridValue L z)
    (Z:∀i,gridCost z (c i)=0)
    (v u:SortedGrid L)(t r:ℝ)(ht:0≤t)(hr:0≤r)
    (Hw:∀i,0≤w i-t*gridCoordinate c v i-r*gridCoordinate c u i)
    (σ:Fin 4→Bool):
    ∃q:Law (Ground 3 L),IsPI q (fun _=>1/3)∧
      z.e*(L:ℝ)^3*(threeOpt L-expect q coverage)=t*gridResidual z v+r*gridResidual z u∧
      t*signedReward c (gridCoordinate c) (fun i=>signReal (σ i)) v+
      r*signedReward c (gridCoordinate c) (fun i=>signReal (σ i)) u≤
      tvDistance (gridProb q) (basisMass c w):=by
  obtain ⟨q,hq,E⟩:=twoRay_realizable hL c hdet.ne' w W v u t r ht hr Hw
  refine ⟨q,hq,?_,?_⟩
  · have H:=gridCost_gap (by omega:0<L) z he q hq
    rw [E,twoRay_weighted_sum] at H
    simp [Z] at H
    rw [opt,←H]
    have Hp:0<(L:ℝ):=by exact_mod_cast (show 0<L from by omega)
    have S:0<z.e*(L:ℝ)^3:=by positivity
    unfold gridCost gridResidual
    field_simp [S.ne'] <;> ring
  · have P:∀x,0≤gridProb q x:=gridProb_nonneg q hq
    have A:∀i,gridCoordinate c (c i)=basisCoord i:=gridCoordinate_basis c hdet.ne'
    have M:∀i,w i=∑x,gridProb q x*gridCoordinate c x i:=
      (grid_coordinate_moment_relation c hdet.ne' (gridProb q) w W).mp
        (gridProb_has_moments (by omega:0<L) q hq)
    have H:∀i,signReal (σ i)=1∨signReal (σ i)= -1:=by
      intro i
      cases h:σ i <;> simp [signReal,h]
    have B:=(signed_reward_representation c inj (gridCoordinate c) (gridProb q) w P A M).1
      (fun i=>signReal (σ i)) H
    rw [E,twoRay_signed_value] at B
    rw [E]
    exact B

#print axioms signed_grid_twoRay_witness
#print axioms signed_grid_local_envelope
#print axioms endpoint_cert_to_reward
#print axioms eval_pEndpointCoeff
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly
