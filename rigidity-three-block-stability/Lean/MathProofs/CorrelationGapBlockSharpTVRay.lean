import MathProofs.CorrelationGapBlockStrictRatio
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open Matrix
open Finset hiding expect
noncomputable section
set_option maxHeartbeats 1500000

theorem support_to_ray {T:Type*}[Fintype T][DecidableEq T]
    (c:Fin 4→T)(inj:Function.Injective c)(v:T)(out:∀i,v≠c i)
    (p:T→ℝ)(w:Fin 4→ℝ)(α:T→Fin 4→ℝ)
    (M:∀i,w i=∑x,p x*α x i)(A:∀i,α (c i)=basisCoord i)
    (S:∀x,(∀i,x≠c i)→x≠v→p x=0):
    p=perturbMass c w α v (p v):=by
  have E:∀x,p x=basisMass c (fun i=>p (c i)) x+p v*pointMass v x:=by
    intro x
    by_cases H:x=v
    · subst x
      simp [basisMass_outside c _ v out,pointMass]
    · by_cases C:∃i,x=c i
      · obtain ⟨i,rfl⟩:=C
        rw [basisMass_eval c inj,pointMass,if_neg H,mul_zero,add_zero]
      · have D:∀i,x≠c i:=fun i h=>C ⟨i,h⟩
        rw [basisMass_outside c _ x D,pointMass,if_neg H,mul_zero,add_zero,S x D H]
  have F:∀i,w i=p (c i)+p v*α v i:=by
    intro i
    rw [M i]
    conv_lhs=>arg 2;ext x;rw [E x]
    simp_rw [add_mul,sum_add_distrib]
    rw [basisMass_weighted_sum]
    simp_rw [A,basisCoord,mul_assoc,←mul_sum,pointMass_sum_mul]
    simp
  unfold perturbMass
  funext x
  rw [E x]
  congr 1
  apply congrArg (fun z=>basisMass c z x)
  funext i
  rw [F i]
  ring

theorem ray_realizable {L:ℕ}(hL:1<L)
    (c:Fin 4→SortedGrid L)(inj:Function.Injective c)(hdet:(gridMatrix c).det≠0)
    (w:Fin 4→ℝ)(W:Matrix.vecMul w (gridMatrix c)=momentVector L)
    (v:SortedGrid L)(out:∀i,v≠c i)(t:ℝ)(ht:0≤t)
    (Hw:∀i,0≤w i-t*gridCoordinate c v i):
    ∃q:Law (Ground 3 L),IsPI q (fun _=>1/3)∧
      gridProb q=perturbMass c w (gridCoordinate c) v t:=by
  let p:=perturbMass c w (gridCoordinate c) v t
  have P:∀x,0≤p x:=by
    intro x
    unfold p perturbMass
    apply add_nonneg
    · unfold basisMass
      exact sum_nonneg (fun i _=>mul_nonneg (Hw i) (by unfold pointMass;split_ifs <;> norm_num))
    · exact mul_nonneg ht (by unfold pointMass;split_ifs <;> norm_num)
  have A:∀i,w i=∑x,p x*gridCoordinate c x i:=by
    intro i
    unfold p
    rw [perturb_weighted_sum]
    simp_rw [gridCoordinate_basis c hdet,basisCoord]
    simp
  have M:GridMoments p:=(grid_coordinate_moment_relation c hdet p w W).mpr A
  exact gridMoments_realize hL p P M
#print axioms support_to_ray
#print axioms ray_realizable

theorem ray_eq_tv {L:ℕ}(hL:1<L)(z:Coeff)(he:0<z.e)
    (opt:threeOpt L=exactGridValue L z)
    (c:Fin 4→SortedGrid L)(inj:Function.Injective c)(hdet:0<(gridMatrix c).det)
    (w:Fin 4→ℝ)(W:Matrix.vecMul w (gridMatrix c)=momentVector L)
    (Z:∀i,gridCost z (c i)=0)
    (v:SortedGrid L)(out:∀i,v≠c i)(vp:0<gridResidual z v)
    (q:Law (Ground 3 L))(hq:IsPI q (fun _=>1/3))
    (t:ℝ)(ht:0≤t)(E:gridProb q=perturbMass c w (gridCoordinate c) v t):
    let K:=z.e*(L:ℝ)^3*gridNormNumerator c v/(2*(gridMatrix c).det*gridResidual z v)
    tvDistance (gridProb q) (basisMass c w)=K*(threeOpt L-expect q coverage):=by
  let K:=z.e*(L:ℝ)^3*gridNormNumerator c v/(2*(gridMatrix c).det*gridResidual z v)
  change tvDistance (gridProb q) (basisMass c w)=K*(threeOpt L-expect q coverage)
  rw [E,perturb_tv c inj w (gridCoordinate c) v out t ht]
  have G:=gridCost_gap (by omega:0<L) z he q hq
  rw [E,perturb_weighted_sum] at G
  simp [Z] at G
  rw [opt,←G]
  have Lp:0<(L:ℝ):=by exact_mod_cast (show 0<L from by omega)
  unfold K gridCost
  rw [gridNormNumerator_eq c hdet]
  change _ = _ * (t*(gridResidual z v/(z.e*(L:ℝ)^3)))
  field_simp [he.ne',Lp.ne',hdet.ne',vp.ne'] <;> ring

theorem cramer_equality_ray {L:ℕ}(hL:1<L)(z:Coeff)(he:0<z.e)
    (opt:threeOpt L=exactGridValue L z)
    (c:Fin 4→SortedGrid L)(inj:Function.Injective c)(hdet:0<(gridMatrix c).det)
    (w:Fin 4→ℝ)(W:Matrix.vecMul w (gridMatrix c)=momentVector L)
    (Z:∀i,gridCost z (c i)=0)
    (v:SortedGrid L)(out:∀i,v≠c i)(vp:0<gridResidual z v)
    (B:∀x,(∀i,x≠c i)→gridResidual z v*gridNormNumerator c x≤gridNormNumerator c v*gridResidual z x)
    (strictB:∀x,(∀i,x≠c i)→x≠v→
        1≤gridNormNumerator c v*gridResidual z x-gridResidual z v*gridNormNumerator c x)
    (q:Law (Ground 3 L))(hq:IsPI q (fun _=>1/3)):
    let K:=z.e*(L:ℝ)^3*gridNormNumerator c v/(2*(gridMatrix c).det*gridResidual z v)
    tvDistance (gridProb q) (basisMass c w)=K*(threeOpt L-expect q coverage)↔
      ∃t:ℝ,0≤t∧(∀i,0≤w i-t*gridCoordinate c v i)∧
        gridProb q=perturbMass c w (gridCoordinate c) v t:=by
  let K:=z.e*(L:ℝ)^3*gridNormNumerator c v/(2*(gridMatrix c).det*gridResidual z v)
  change tvDistance (gridProb q) (basisMass c w)=K*(threeOpt L-expect q coverage)↔_
  constructor
  · intro Eq
    have H:=cramer_equality_support hL z he opt c inj hdet w W Z v vp B strictB q hq
    change tvDistance (gridProb q) (basisMass c w)=K*(threeOpt L-expect q coverage)→_ at H
    have M:∀i,w i=∑x,gridProb q x*gridCoordinate c x i:=
      (grid_coordinate_moment_relation c hdet.ne' (gridProb q) w W).mp
       (gridProb_has_moments (by omega:0<L) q hq)
    have E:=support_to_ray c inj v out (gridProb q) w (gridCoordinate c) M (gridCoordinate_basis c hdet.ne') (H Eq)
    refine ⟨gridProb q v,gridProb_nonneg q hq _,?_,E⟩
    intro i
    have F:=congrFun E (c i)
    rw [perturbMass,basisMass_eval c inj,pointMass,if_neg (Ne.symm (out i)),mul_zero,add_zero] at F
    exact F ▸ gridProb_nonneg q hq (c i)
  · rintro ⟨t,ht,Hw,E⟩
    exact ray_eq_tv hL z he opt c inj hdet w W Z v out vp q hq t ht E
#print axioms ray_eq_tv
#print axioms cramer_equality_ray
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly
