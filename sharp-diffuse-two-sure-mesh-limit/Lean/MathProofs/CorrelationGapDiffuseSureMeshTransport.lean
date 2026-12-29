import MathProofs.CorrelationGapTwoSureAffineContinuumOuter
import MathProofs.CorrelationGapDiffuseSureGlobalSharp
namespace MathProofs.DiffuseTwoSure
open Finset MeasureTheory intervalIntegral Set MathProofs.TwoSureAffineEnvelope
open scoped Interval
noncomputable section
set_option maxHeartbeats 0
variable {ι:Type*} [DecidableEq ι]

theorem mean_mass (r q:ℝ):r*contMean r q=rawMass r q:=by
  have E:=intervalIntegral.smul_integral_comp_mul_left (a:=0) (b:=1)
    (fun z:ℝ=>r+max (q-z) 0) r
  simp only [mul_zero,mul_one,smul_eq_mul] at E
  simpa only [contMean,stageAt,rawMass,mul_comm r] using E

theorem revealed_mass (r q v:ℝ):r*contRevealed r q v=outerMass r v q:=by
  have E:=intervalIntegral.smul_integral_comp_mul_left (a:=0) (b:=1)
    (fun z:ℝ=>max q (r+max (v-z) 0)) r
  simp only [mul_zero,mul_one,smul_eq_mul] at E
  simpa only [contRevealed,stageAt,outerMass,mul_comm r] using E

theorem hidden_mass (r q v:ℝ)(r0:0 ≤ r):
    r*contHidden r q v=max (r*q) (rawMass r v):=by
  unfold contHidden
  rw [mul_max_of_nonneg _ _ r0,mean_mass]

theorem diffuseH_split (u v:ℝ):
    diffuseH u v=1/3+(∫ p in (0:ℝ)..1,p*contHidden p u v)+
      (∫ p in (0:ℝ)..1,p*contHidden p v u):=by
  have E:(∫ p in (0:ℝ)..1,max (p*v) (rawMass p u)+max (p*u) (rawMass p v))=
    ∫ p in (0:ℝ)..1,p*contHidden p u v+p*contHidden p v u:=by
    apply intervalIntegral.integral_congr
    intro p hp
    rw [uIcc_of_le (by norm_num:(0:ℝ) ≤ 1)] at hp
    change max (p*v) (rawMass p u)+max (p*u) (rawMass p v)=p*contHidden p u v+p*contHidden p v u
    rw [hidden_mass p u v hp.1,hidden_mass p v u hp.1,add_comm]
  have C:Continuous (fun p:ℝ=>p*contHidden p u v):=continuous_id.mul (contHidden_cont u v)
  have D:Continuous (fun p:ℝ=>p*contHidden p v u):=continuous_id.mul (contHidden_cont v u)
  unfold diffuseH
  rw [E,intervalIntegral.integral_add (C.intervalIntegrable 0 1) (D.intervalIntegrable 0 1)]
  ring

theorem diffuseR_split (u v:ℝ):
    diffuseR u v=1/3+(∫ p in (0:ℝ)..1,p*contRevealed p u v)+
      (∫ p in (0:ℝ)..1,p*contRevealed p v u):=by
  have E:(∫ p in (0:ℝ)..1,outerMass p u v+outerMass p v u)=
    ∫ p in (0:ℝ)..1,p*contRevealed p u v+p*contRevealed p v u:=by
    apply intervalIntegral.integral_congr
    intro p hp
    change outerMass p u v+outerMass p v u=p*contRevealed p u v+p*contRevealed p v u
    rw [revealed_mass,revealed_mass,add_comm]
  have C:Continuous (fun p:ℝ=>p*contRevealed p u v):=continuous_id.mul (contRevealed_cont u v)
  have D:Continuous (fun p:ℝ=>p*contRevealed p v u):=continuous_id.mul (contRevealed_cont v u)
  unfold diffuseR
  rw [E,intervalIntegral.integral_add (C.intervalIntegrable 0 1) (D.intervalIntegrable 0 1)]
  ring

theorem actual_hidden_mesh (S:Finset ι)(a:ι→ℝ)(e u v:ℝ)(e0:0 ≤ e)
    (A:∀i∈S,0 ≤ a i ∧ a i ≤ e)(N:total a S=1):
    |subsetHidden S a u v-diffuseH u v|≤Real.sqrt e:=by
  have X:=hidden_direction_mesh S a e u v e0 A
  have Y:=hidden_direction_mesh S a e v u e0 A
  rw [N,mul_one] at X Y
  simp only [mul_one] at X Y
  rw [diffuseH_split,subsetHidden,N]
  simp_rw [mul_add,sum_add_distrib]
  have Z:1/3+(∑T∈S.powerset,outerWeight S T*hiddenOuter T a u v)+
      (∑T∈S.powerset,outerWeight S T*hiddenOuter T a v u)-
      (1/3+(∫ p in (0:ℝ)..1,p*contHidden p u v)+
      (∫ p in (0:ℝ)..1,p*contHidden p v u))=
      ((∑T∈S.powerset,outerWeight S T*hiddenOuter T a u v)-
        (∫ p in (0:ℝ)..1,p*contHidden p u v))+
      ((∑T∈S.powerset,outerWeight S T*hiddenOuter T a v u)-
        (∫ p in (0:ℝ)..1,p*contHidden p v u)):=by ring
  have L:=abs_add_le ((∑T∈S.powerset,outerWeight S T*hiddenOuter T a u v)-
        (∫ p in (0:ℝ)..1,p*contHidden p u v))
      ((∑T∈S.powerset,outerWeight S T*hiddenOuter T a v u)-
        (∫ p in (0:ℝ)..1,p*contHidden p v u))
  rw [←Z] at L
  -- Align the parenthesized integral expression.
  have W:1/3+((∑T∈S.powerset,outerWeight S T*hiddenOuter T a u v)+
        (∑T∈S.powerset,outerWeight S T*hiddenOuter T a v u))=
      1/3+(∑T∈S.powerset,outerWeight S T*hiddenOuter T a u v)+
        (∑T∈S.powerset,outerWeight S T*hiddenOuter T a v u):=by ring
  rw [W]
  linarith only [X,Y,L]

theorem actual_revealed_mesh (S:Finset ι)(a:ι→ℝ)(e u v:ℝ)(e0:0 ≤ e)
    (A:∀i∈S,0 ≤ a i ∧ a i ≤ e)(N:total a S=1):
    |subsetRevealed S a u v-diffuseR u v|≤Real.sqrt e:=by
  have X:=revealed_direction_mesh S a e u v e0 A
  have Y:=revealed_direction_mesh S a e v u e0 A
  rw [N,mul_one] at X Y
  simp only [mul_one] at X Y
  rw [diffuseR_split,subsetRevealed,N]
  simp_rw [mul_add,sum_add_distrib]
  have Z:1/3+(∑T∈S.powerset,outerWeight S T*revealedOuter T a u v)+
      (∑T∈S.powerset,outerWeight S T*revealedOuter T a v u)-
      (1/3+(∫ p in (0:ℝ)..1,p*contRevealed p u v)+
      (∫ p in (0:ℝ)..1,p*contRevealed p v u))=
      ((∑T∈S.powerset,outerWeight S T*revealedOuter T a u v)-
        (∫ p in (0:ℝ)..1,p*contRevealed p u v))+
      ((∑T∈S.powerset,outerWeight S T*revealedOuter T a v u)-
        (∫ p in (0:ℝ)..1,p*contRevealed p v u)):=by ring
  have L:=abs_add_le ((∑T∈S.powerset,outerWeight S T*revealedOuter T a u v)-
        (∫ p in (0:ℝ)..1,p*contRevealed p u v))
      ((∑T∈S.powerset,outerWeight S T*revealedOuter T a v u)-
        (∫ p in (0:ℝ)..1,p*contRevealed p v u))
  rw [←Z] at L
  have W:1/3+((∑T∈S.powerset,outerWeight S T*revealedOuter T a u v)+
        (∑T∈S.powerset,outerWeight S T*revealedOuter T a v u))=
      1/3+(∑T∈S.powerset,outerWeight S T*revealedOuter T a u v)+
        (∑T∈S.powerset,outerWeight S T*revealedOuter T a v u):=by ring
  rw [W]
  linarith only [X,Y,L]

#print axioms mean_mass
#print axioms revealed_mass
#print axioms diffuseH_split
#print axioms diffuseR_split
#print axioms actual_hidden_mesh
#print axioms actual_revealed_mesh
end
end MathProofs.DiffuseTwoSure
