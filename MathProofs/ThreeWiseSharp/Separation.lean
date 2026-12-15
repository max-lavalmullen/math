import MathProofs.ThreeWiseSharp.Orbit7
import MathProofs.ThreeWiseSharp.Orbit17
import MathProofs.ThreeWiseSharp.Orbit25
import MathProofs.ThreeWiseSharp.Orbit26
import MathProofs.ThreeWiseSharp.Orbit27
import MathProofs.ThreeWiseSharp.Orbit28
import MathProofs.ThreeWiseSharp.Orbit35
import MathProofs.ThreeWiseEquality.ExactEquality
import MathProofs.ThreeWiseFour.BoxCap

namespace MathProofs.ConcaveCoverage.Box
open scoped BigOperators
open Finset
open CorrelationGapAlmostIndependent
open CorrelationGapFinite (expect HasMarginals total hit single productLaw)
open MathProofs.ThreeWiseFour.Bits (decodedBundle encBundle uncoded_coded relabelBundle relabelObjective relabelLaw moveMask)
open MathProofs.ThreeWiseFour.Cone (encodedRayValue)
open MathProofs.ThreeWiseFour.Cone.ExactRayOrbits (rays reps root ps psBijective permId rootCheck mapCheck)
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

theorem certified19 {v : Ray} {c : ℤ} {T : GridTree}
    (h : tree19 v c (fun _ => 0) (fun _ => 64) T) (hc : c = signedMass v)
    (x : RV) (hx : ∀ i, 0≤x i ∧ x i≤1) (d : ℝ) (hd : Best x d)
    (p : Unrestricted) (hp : HasMarginals p x) :
    (19/27:ℝ)*expect p (fRay v) ≤ expect (shift x d) (fRay v) := by
  rw [expect_ray_index,expect_ray_shift]
  obtain ⟨W,hW,rfl,hmin⟩ := hd
  refine tree_retains19 h hc x (fun j => p (bm j)) hx (fun j => hp.nonneg _) ?_
    ?_ _ (CorrelationGapFinite.productLaw_nonneg x hx W) ?_
  · rw [bm.sum_comp p, hp.mass]
  · intro i
    have hi := bm.sum_comp (fun S : Bundle I => p S * CorrelationGapFinite.bit (S i))
    exact hi.trans (hp.first i)
  · intro j hj
    rw [cell_prod]
    exact hmin _ (by simp [parity_index,hj])

theorem encoded19 {v : Ray} {c : ℤ} {T : GridTree}
    (h : tree19 v c (fun _ => 0) (fun _ => 64) T) (hc : c=signedMass v)
    (x : RV) (hx : ∀ i, 0≤x i ∧ x i≤1) (d : ℝ) (hd : Best x d)
    (p : Unrestricted) (hp : HasMarginals p x) :
    (19/27:ℝ)*expect p (encodedRayValue v) ≤ expect (shift x d) (encodedRayValue v) := by
  apply transfer_relabel_bound _ revE x d p _
  rw [relabel_encoded_rev]
  exact certified19 h hc (x ∘ revE) (fun i => hx (revE i)) d (best_relabel revE hd)
    (relabelLaw revE p) (marginals_relabel revE hp)

def orbit19Value : Fin 11 → Ray :=
  ![capInt 8 1,capInt 12 1,capInt 14 1,sharpRay7,capInt 15 1,
    sharpRay17,sharpRay25,sharpRay26,sharpRay27,sharpRay28,sharpRay35]

theorem orbit19_match : ∀ r k, orbit19Value r k = rays (reps r) k := by decide +kernel

theorem orbit19_bound (r : Fin 11) (hr : r≠0 ∧ r≠1 ∧ r≠2 ∧ r≠4)
    (x : RV) (hx : ∀ i, 0≤x i ∧ x i≤1) (d : ℝ) (hd : Best x d)
    (p : Unrestricted) (hp : HasMarginals p x) :
    (19/27:ℝ)*expect p (rayPay (reps r)) ≤ expect (shift x d) (rayPay (reps r)) := by
  unfold rayPay
  rw [←funext (orbit19_match r)]
  fin_cases r
  · exact (hr.1 rfl).elim
  · exact (hr.2.1 rfl).elim
  · exact (hr.2.2.1 rfl).elim
  · exact encoded19 sharpTree7_ok sharpMass7 x hx d hd p hp
  · exact (hr.2.2.2 rfl).elim
  · exact encoded19 sharpTree17_ok sharpMass17 x hx d hd p hp
  · exact encoded19 sharpTree25_ok sharpMass25 x hx d hd p hp
  · exact encoded19 sharpTree26_ok sharpMass26 x hx d hd p hp
  · exact encoded19 sharpTree27_ok sharpMass27 x hx d hd p hp
  · exact encoded19 sharpTree28_ok sharpMass28 x hx d hd p hp
  · exact encoded19 sharpTree35_ok sharpMass35 x hx d hd p hp

theorem nonbinary_root19 : ∀ j, Nonbinary j →
    root j≠0 ∧ root j≠1 ∧ root j≠2 ∧ root j≠4 := by
  unfold Nonbinary
  decide +kernel

theorem nonbinary_separation19 (j : Fin 41) (hj : Nonbinary j)
    (x : RV) (hx : ∀ i, 0≤x i ∧ x i≤1) (d : ℝ) (hd : Best x d)
    (p : Unrestricted) (hp : HasMarginals p x) :
    (19/27:ℝ)*expect p (rayPay j) ≤ expect (shift x d) (rayPay j) := by
  let f := ps (permId j)
  let e : Equiv.Perm I := Equiv.ofBijective f (psBijective _)
  have hf' : relabelObjective e (rayPay j) = rayPay (reps (root j)) := by
    funext S
    obtain ⟨B,rfl⟩ := (relabelBundle e).surjective S
    unfold relabelObjective
    rw [Equiv.symm_apply_apply]
    have hc := rootCheck j (encBundle B)
    rw [←mapCheck] at hc
    unfold moveMask at hc
    rw [uncoded_coded] at hc
    change ((rays j (encBundle B) : ℤ) : ℝ) =
      ((rays (reps (root j)) (encBundle (fun i => B (f i))) : ℤ) : ℝ)
    exact_mod_cast hc.symm
  apply transfer_relabel_bound _ e x d p _
  rw [hf']
  exact orbit19_bound (root j) (nonbinary_root19 j hj) (x ∘ e) (fun i => hx (e i)) d (best_relabel e hd)
      (relabelLaw e p) (marginals_relabel e hp)

theorem proper_binary19 (x : RV) (hx : ∀ i,0≤x i ∧ x i≤1) (d : ℝ) (hd : Best x d)
    (p : Unrestricted) (hp : HasMarginals p x) (A : Finset I) (hA : A≠univ) :
    (19/27:ℝ)*expect p (hit A) ≤ expect (shift x d) (hit A) := by
  have hB := proper_hit_bound 2 x hx A hA
  norm_num [ParityBalance.independentRetention] at hB
  have hpmin := hit_upper_min hp A
  unfold shift
  rw [expect_hit_proper_shift x (-d) hA, CorrelationGapFinite.productLaw_hit]
  exact (mul_le_mul_of_nonneg_left hpmin (by norm_num)).trans hB

theorem nonfull_separation19 (j : Fin 41) (hj : j≠16)
    (x : RV) (hx : ∀ i,0≤x i ∧ x i≤1) (d : ℝ) (hd : Best x d)
    (p : Unrestricted) (hp : HasMarginals p x) :
    (19/27:ℝ)*expect p (rayPay j) ≤ expect (shift x d) (rayPay j) := by
  rcases binary_partition j with h | hn | ⟨m,hm,hk⟩
  · exact (hj h).elim
  · exact nonbinary_separation19 j hn x hx d hd p hp
  · have he : rayPay j = hit (maskSet m) := by
      unfold rayPay
      rw [funext hk,capInt_value]
      change maskRank (maskSet m) 1 = hit (maskSet m)
      exact maskRank_one _
    rw [he]
    exact proper_binary19 x hx d hd p hp _ (proper_masks_data m hm)

/-- Uniform linear separation in comparator value off the full-coverage generator. -/
theorem ray_mixture_separation19 (x : RV) (hx : ∀ i,0≤x i ∧ x i≤1) (d : ℝ) (hd : Best x d)
    (p : Unrestricted) (hp : HasMarginals p x) (w : Fin 41 → ℝ) (hw : ∀ j,0≤w j)
    (f : Payoff) (hf : f=fun S => ∑ j,w j*rayPay j S) :
    (∑ j : Fin 41, if j=16 then w j*(expect (shift x d) (rayPay j)-(11/16:ℝ)*expect p (rayPay j))
      else (7/432:ℝ)*w j*expect p (rayPay j)) ≤
      expect (shift x d) f-(11/16:ℝ)*expect p f := by
  have hsum : (∑ j : Fin 41,w j*(expect (shift x d) (rayPay j)-(11/16:ℝ)*expect p (rayPay j))) =
      expect (shift x d) f-(11/16:ℝ)*expect p f := by
    rw [hf]
    change _ = expect (shift x d) (fun S => ∑ j,w j*encodedRayValue (rays j) S)-
      (11/16:ℝ)*expect p (fun S => ∑ j,w j*encodedRayValue (rays j) S)
    rw [expect_ray_mix,expect_ray_mix]
    simp only [rayPay,mul_sub,Finset.sum_sub_distrib,mul_sum]
    congr 1
    apply sum_congr rfl
    intro j _
    ring
  rw [←hsum]
  apply sum_le_sum
  intro j _
  by_cases hj : j=16
  · rw [if_pos hj]
  · rw [if_neg hj]
    have b := nonfull_separation19 j hj x hx d hd p hp
    have H := mul_le_mul_of_nonneg_left b (hw j)
    nlinarith only [H]

#print axioms nonfull_separation19
#print axioms ray_mixture_separation19
end
end MathProofs.ConcaveCoverage.Box
