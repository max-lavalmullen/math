import MathProofs.CorrelationGapBlockThreeExactGlobal
import MathProofs.CorrelationGapBlockThreeExactWitness
namespace MathProofs.CorrelationGapBlockThreeExactDual
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockThreeSharp
open MathProofs.CorrelationGapBlockThreeLattice
open Finset hiding expect
open Filter Topology
noncomputable section
set_option maxHeartbeats 1500000

def exactValue (u:Fin 21)(n:ℕ):ℝ:=
  19/27+49/486*periodT u n-(periodT u n)^2*
    (k (periodR u) (periodT u n) (periodDelta u)+(2/3)*g (periodR u) (periodT u n) (periodDelta u))

theorem period_residue (u:Fin 21)(n:ℕ):periodSize u n%3=(periodR u).val:=by
  rw [period_size_eq]
  unfold secondSize
  have H: (periodR u).val<3:=(periodR u).isLt
  omega

theorem period_active_aligned (u:Fin 21)(n:ℕ):
    ∃j:ℤ,a (periodT u n) (periodDelta u)-1/3=
      periodT u n*((j:ℝ)-((periodR u).val:ℝ)/3):=by
  let L:=periodSize u n
  let J:=periodCount u n
  let r:=periodR u
  have P:0<(L:ℝ):=by unfold L periodSize;positivity
  have H:(L:ℝ)=3*((L/3:ℕ):ℝ)+(r.val:ℝ):=by
    exact_mod_cast (show L=3*(L/3)+r.val by have E:=period_residue u n;change L%3=r.val at E;omega)
  refine ⟨(J:ℤ)-(L/3:ℕ),?_⟩
  rw [←periodA_eq]
  change (J:ℝ)/(L:ℝ)-1/3=(1/(L:ℝ))*((((J:ℤ)-(L/3:ℕ):ℤ):ℝ)-(r.val:ℝ)/3)
  rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast]
  field_simp [P.ne']
  linarith only [H]

theorem exact_residual_nonneg_eventual (u:Fin 21):
    ∀ᶠ n in atTop,∀S:Bundle (Ground 3 (periodSize u n)),
      0≤residual (periodR u) (periodT u n) (periodDelta u) (fun i=>centeredOcc S i):=by
  have G:=global_grid_eventual (periodR u) (periodDelta u) (periodT u) (periodT_tendsto u) (periodDelta_near u)
  filter_upwards [G] with n H
  intro S
  let L:=periodSize u n
  have lp:0<L:=by unfold L periodSize;omega
  have E:∀i:Fin 3,centeredOcc S i=periodT u n*((latticeIndex S i:ℝ)-((periodR u).val:ℝ)/3):=by
    intro i
    have H:=centeredOcc_lattice lp S i
    change centeredOcc S i=periodT u n*((latticeIndex S i:ℝ)-(periodSize u n%3:ℕ)/3) at H
    rwa [period_residue] at H
  have C:(fun i=>centeredOcc S i)=
      (fun i=>periodT u n*latticePoint (periodR u) (latticeIndex S 0) (latticeIndex S 1) (latticeIndex S 2) i):=by
    funext i
    fin_cases i <;> rw [E] <;> rfl
  have B:∀i:Fin 3,-(1/3:ℝ)≤centeredOcc S i ∧ centeredOcc S i≤2/3:=by
    intro i
    have H:=occupancy_bounds lp S i
    unfold centeredOcc
    constructor <;> linarith
  have B':∀i:Fin 3,-(1/3:ℝ)≤periodT u n*latticePoint (periodR u) (latticeIndex S 0) (latticeIndex S 1) (latticeIndex S 2) i ∧
      periodT u n*latticePoint (periodR u) (latticeIndex S 0) (latticeIndex S 1) (latticeIndex S 2) i≤2/3:=by
    intro i
    have H:=congrFun C i
    change centeredOcc S i=periodT u n*latticePoint (periodR u) (latticeIndex S 0) (latticeIndex S 1) (latticeIndex S 2) i at H
    rw [←H]
    exact B i
  rw [C]
  exact H (period_t_positive u n) (period_active_aligned u n) _ _ _ B' 

theorem expect_sum3_centered {l:ℕ}(hl:0<l)(q:Law (Ground 3 l))(hq:IsPI q (fun _=>1/3)):
    expect q (fun S=>sum3 (fun i=>centeredOcc S i))=0:=by
  unfold sum3
  simp_rw [expect_fn_add,centeredOcc_mean hl q hq]
  norm_num

theorem expect_sq3_centered {l:ℕ}(hl:0<l)(q:Law (Ground 3 l))(hq:IsPI q (fun _=>1/3)):
    expect q (fun S=>sq3 (fun i=>centeredOcc S i))=2/(3*(l:ℝ)):=expect_sqNorm_centered hl q hq

theorem expect_cross3_centered {l:ℕ}(hl:0<l)(q:Law (Ground 3 l))(hq:IsPI q (fun _=>1/3)):
    expect q (fun S=>cross3 (fun i=>centeredOcc S i))=0:=by
  unfold cross3
  simp_rw [expect_fn_add,centeredOcc_cov hl q hq]
  norm_num [show (0:Fin 3)≠1 by decide,show (1:Fin 3)≠2 by decide,show (2:Fin 3)≠0 by decide]

theorem exact_residual_expect (u:Fin 21)(n:ℕ)(q:Law (Ground 3 (periodSize u n)))(hq:IsPI q (fun _=>1/3)):
    expect q (fun S=>residual (periodR u) (periodT u n) (periodDelta u) (fun i=>centeredOcc S i))=
      exactValue u n-expect q coverage:=by
  let r:=periodR u
  let t:=periodT u n
  let δ:=periodDelta u
  have lp:0<periodSize u n:=by unfold periodSize;omega
  unfold residual
  rw [expect_fn_sub,expect_fn_add,expect_fn_add,expect_fn_add,expect_fn_const q _ hq.toHasMarginals,
      expect_fn_scale,expect_fn_scale,expect_fn_scale,expect_sum3_centered lp q hq,
      expect_sq3_centered lp q hq,expect_cross3_centered lp q hq]
  unfold p3
  rw [expect_P_centered lp q hq]
  unfold exactValue periodT
  ring

theorem residual_center_zero (r:Fin 3)(t δ:ℝ)(hd:determinant r t δ≠0)(v:Fin 4):
    residual r t δ (secondCenter r t (a t δ) v)=0:=by
  fin_cases v
  · exact active_contact_zero r t δ hd
  · exact full_contact_zero r t δ hd
  · exact residual_low_zero r t δ
  · exact residual_high_zero r t δ

theorem exactWitness_residual_zero (u:Fin 21)(n:ℕ)
    (hd:determinant (periodR u) (periodT u n) (periodDelta u)≠0):
    expect (exactWitness u n)
      (fun S=>residual (periodR u) (periodT u n) (periodDelta u) (fun i=>centeredOcc S i))=0:=by
  unfold exactWitness
  rw [mixture_expect]
  apply Finset.sum_eq_zero
  intro v _
  rw [orbit_expect_const]
  · have E:∀i,centeredOcc (exactSeed u n v) i=
        secondCenter (periodR u) (periodT u n) (a (periodT u n) (periodDelta u)) v.1 (i+v.2):=by
      intro i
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

theorem exact_period_optimum (u:Fin 21):
    ∀ᶠ n in atTop,threeOpt (periodSize u n)=exactValue u n:=by
  have D:=determinant_eventual (periodR u) (periodDelta u) (periodT u) (periodT_tendsto u)
  filter_upwards [D,exactWitness_PI_eventual u,exact_residual_nonneg_eventual u] with n hd hq H
  let q:=exactWitness u n
  have E:=exactWitness_residual_zero u n hd
  rw [exact_residual_expect u n q hq] at E
  have W:expect q coverage=exactValue u n:=by linarith only [E]
  have M:expect q coverage∈threeValues (periodSize u n):=⟨q,hq,rfl⟩
  have B:∀v∈threeValues (periodSize u n),v≤exactValue u n:=by
    rintro v ⟨p,hp,rfl⟩
    have A:0≤expect p (fun S=>residual (periodR u) (periodT u n) (periodDelta u) (fun i=>centeredOcc S i)):=by
      unfold expect
      exact sum_nonneg (fun S _=>mul_nonneg (hp.nonneg S) (H S))
    rw [exact_residual_expect u n p hp] at A
    linarith only [A]
  unfold threeOpt
  apply le_antisymm (csSup_le ⟨_,M⟩ B)
  rw [←W]
  exact le_csSup ⟨_,B⟩ M

def finiteExactValue (L:ℕ):ℝ:=exactValue ⟨L%21,Nat.mod_lt _ (by decide)⟩ (L/21-1)

/-- One common eventual threshold works over all 21 residue classes. -/
theorem exact_all_large_optimum:
    ∀ᶠ L:ℕ in atTop,threeOpt L=finiteExactValue L:=by
  have E:∀ᶠ n:ℕ in atTop,∀u:Fin 21,threeOpt (periodSize u n)=exactValue u n:=
    eventually_all.2 exact_period_optimum
  obtain ⟨N,H⟩:=eventually_atTop.1 E
  refine eventually_atTop.2 ⟨21*(N+1),?_⟩
  intro L Lh
  let u:Fin 21:=⟨L%21,Nat.mod_lt _ (by decide)⟩
  let n:=L/21-1
  have hn:N≤n:=by unfold n;omega
  have S:periodSize u n=L:=by unfold periodSize u n;simp;omega
  have G:=H n hn u
  rw [S] at G
  exact G

#print axioms exact_residual_nonneg_eventual
#print axioms exactWitness_residual_zero
#print axioms exact_period_optimum
#print axioms exact_all_large_optimum
end
end MathProofs.CorrelationGapBlockThreeExactDual
