import MathProofs.ThreeWiseEquality.Orbit7
import MathProofs.ThreeWiseEquality.Orbit17
import MathProofs.ThreeWiseEquality.Orbit25
import MathProofs.ThreeWiseEquality.Orbit26
import MathProofs.ThreeWiseEquality.Orbit27
import MathProofs.ThreeWiseEquality.Orbit28
import MathProofs.ThreeWiseEquality.Orbit35
import MathProofs.ThreeWiseEquality.StrictUnion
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

abbrev Payoff := MathProofs.ThreeWiseFour.Bits.Bundle → ℝ
abbrev Unrestricted := MathProofs.ThreeWiseFour.Bits.Law
abbrev uniform4 (x : RV) : Prop := ∀ i, x i=1/4
def rayPay (j : Fin 41) : Payoff := encodedRayValue (rays j)
def Nonbinary (j : Fin 41) : Prop := ∃ k : M, 1 < rays j k

theorem certified7 {v : Ray} {c : ℤ} {T : GridTree}
    (h : tree7 v c (fun _ => 0) (fun _ => 64) T) (hc : c = signedMass v)
    (x : RV) (hx : ∀ i, 0≤x i ∧ x i≤1) (d : ℝ) (hd : Best x d)
    (p : Unrestricted) (hp : HasMarginals p x) :
    (7/10:ℝ)*expect p (fRay v) ≤ expect (shift x d) (fRay v) := by
  rw [expect_ray_index,expect_ray_shift]
  obtain ⟨W,hW,rfl,hmin⟩ := hd
  refine tree_retains7 h hc x (fun j => p (bm j)) hx (fun j => hp.nonneg _) ?_
    ?_ _ (CorrelationGapFinite.productLaw_nonneg x hx W) ?_
  · rw [bm.sum_comp p, hp.mass]
  · intro i
    have hi := bm.sum_comp (fun S : Bundle I => p S * CorrelationGapFinite.bit (S i))
    exact hi.trans (hp.first i)
  · intro j hj
    rw [cell_prod]
    exact hmin _ (by simp [parity_index,hj])

theorem transfer_relabel_bound (rat : ℝ) (e : Equiv.Perm I)
    (x : RV) (d : ℝ) (p : Unrestricted) (f : Payoff)
    (h : rat*expect (relabelLaw e p) (relabelObjective e f) ≤
        expect (shift (x ∘ e) d) (relabelObjective e f)) :
    rat*expect p f ≤ expect (shift x d) f := by
  rwa [← shift_relabel, MathProofs.ThreeWiseFour.Bits.relabel_expect,
    MathProofs.ThreeWiseFour.Bits.relabel_expect] at h

theorem encoded7 {v : Ray} {c : ℤ} {T : GridTree}
    (h : tree7 v c (fun _ => 0) (fun _ => 64) T) (hc : c=signedMass v)
    (x : RV) (hx : ∀ i, 0≤x i ∧ x i≤1) (d : ℝ) (hd : Best x d)
    (p : Unrestricted) (hp : HasMarginals p x) :
    (7/10:ℝ)*expect p (encodedRayValue v) ≤ expect (shift x d) (encodedRayValue v) := by
  apply transfer_relabel_bound _ revE x d p _
  rw [relabel_encoded_rev]
  exact certified7 h hc (x ∘ revE) (fun i => hx (revE i)) d (best_relabel revE hd)
    (relabelLaw revE p) (marginals_relabel revE hp)

def orbit7Value : Fin 11 → Ray :=
  ![capInt 8 1,capInt 12 1,capInt 14 1,strictRay7,capInt 15 1,
    strictRay17,strictRay25,strictRay26,strictRay27,strictRay28,strictRay35]

theorem orbit7_match : ∀ r k, orbit7Value r k = rays (reps r) k := by decide +kernel

theorem orbit7_bound (r : Fin 11) (hr : r≠0 ∧ r≠1 ∧ r≠2 ∧ r≠4)
    (x : RV) (hx : ∀ i, 0≤x i ∧ x i≤1) (d : ℝ) (hd : Best x d)
    (p : Unrestricted) (hp : HasMarginals p x) :
    (7/10:ℝ)*expect p (rayPay (reps r)) ≤ expect (shift x d) (rayPay (reps r)) := by
  unfold rayPay
  rw [←funext (orbit7_match r)]
  fin_cases r
  · exact (hr.1 rfl).elim
  · exact (hr.2.1 rfl).elim
  · exact (hr.2.2.1 rfl).elim
  · exact encoded7 strictTree7_ok strictMass7 x hx d hd p hp
  · exact (hr.2.2.2 rfl).elim
  · exact encoded7 strictTree17_ok strictMass17 x hx d hd p hp
  · exact encoded7 strictTree25_ok strictMass25 x hx d hd p hp
  · exact encoded7 strictTree26_ok strictMass26 x hx d hd p hp
  · exact encoded7 strictTree27_ok strictMass27 x hx d hd p hp
  · exact encoded7 strictTree28_ok strictMass28 x hx d hd p hp
  · exact encoded7 strictTree35_ok strictMass35 x hx d hd p hp

theorem nonbinary_root : ∀ j, Nonbinary j →
    root j≠0 ∧ root j≠1 ∧ root j≠2 ∧ root j≠4 := by
  unfold Nonbinary
  decide +kernel

theorem nonbinary_separation (j : Fin 41) (hj : Nonbinary j)
    (x : RV) (hx : ∀ i, 0≤x i ∧ x i≤1) (d : ℝ) (hd : Best x d)
    (p : Unrestricted) (hp : HasMarginals p x) :
    (7/10:ℝ)*expect p (rayPay j) ≤ expect (shift x d) (rayPay j) := by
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
  exact orbit7_bound (root j) (nonbinary_root j hj) (x ∘ e) (fun i => hx (e i)) d (best_relabel e hd)
      (relabelLaw e p) (marginals_relabel e hp)

theorem gen_nonneg : ∀ (j : Fin 41) (k : M), 0≤rays j k := by decide +kernel

theorem rayPay_nonneg (j : Fin 41) (S : Bundle I) : 0≤rayPay j S := by
  change 0≤(rays j (encBundle S) : ℝ)
  exact_mod_cast gen_nonneg j (encBundle S)

theorem ray_uniform_positive_data : ∀ j : Fin 41, ∃ i : I, 0 < rays j (encBundle (single i)) ∧
    ∀ k : M, decodedBundle k i=true → rays j (encBundle (single i)) ≤ rays j k := by
  decide +kernel

theorem ray_uniform_positive (j : Fin 41) (x : RV) (hx : uniform4 x)
    (p : Unrestricted) (hp : HasMarginals p x) : 0 < expect p (rayPay j) := by
  obtain ⟨i,hi,hm⟩ := ray_uniform_positive_data j
  let c : ℝ := rays j (encBundle (single i))
  have hc : 0 < c := by dsimp [c]; exact_mod_cast hi
  have lb : c*x i ≤ expect p (rayPay j) := by
    calc
      _ = ∑ S : Bundle I, p S*(c*CorrelationGapFinite.bit (S i)) := by
        rw [←hp.first i]
        unfold CorrelationGapFinite.marginal CorrelationGapFinite.expect
        rw [mul_sum]
        apply sum_congr rfl
        intro S _
        ring
      _ ≤ _ := by
        apply sum_le_sum
        intro S _
        apply mul_le_mul_of_nonneg_left _ (hp.nonneg S)
        cases hS : S i
        · simpa [hS,CorrelationGapFinite.bit] using rayPay_nonneg j S
        · simp only [hS,CorrelationGapFinite.bit,if_true,mul_one]
          have hh := hm (encBundle S) (by rwa [uncoded_coded])
          change (rays j (encBundle (single i)) : ℝ) ≤ (rays j (encBundle S) : ℝ)
          exact_mod_cast hh
  exact (by rw [hx i]; positivity : 0<c*x i).trans_le lb

theorem binary_partition : ∀ j : Fin 41, j=16 ∨ Nonbinary j ∨
    ∃ m : M, m≠15 ∧ ∀ k : M, rays j k=capInt m 1 k := by
  unfold Nonbinary
  decide +kernel

theorem proper_masks_data : ∀ m : M, m≠15 → maskSet m≠(univ : Finset I) := by decide +kernel

theorem full_ray_eq_hit : rayPay 16 = hit univ := by
  have h : ∀ k : M, rays 16 k = capInt 15 1 k := by decide +kernel
  unfold rayPay
  rw [funext h,capInt_value]
  change maskRank (maskSet 15) 1 = hit univ
  rw [maskRank_one]
  have hu : maskSet 15=(univ : Finset I) := by decide +kernel
  rw [hu]

theorem hit_upper_min {x : RV} {p : Unrestricted} (hp : HasMarginals p x) (A : Finset I) :
    expect p (hit A) ≤ min (∑ i ∈ A,x i) 1 := by
  apply le_min (expect_hit_le_marginal_sum hp A)
  calc
    _ ≤ ∑ S : Bundle I,p S :=
      sum_le_sum (fun S _ => mul_le_of_le_one_right (hp.nonneg S) (by unfold hit; split <;> norm_num))
    _ = 1 := hp.mass

theorem proper_binary7 (x : RV) (hx : ∀ i,0≤x i ∧ x i≤1) (d : ℝ) (hd : Best x d)
    (p : Unrestricted) (hp : HasMarginals p x) (A : Finset I) (hA : A≠univ) :
    (7/10:ℝ)*expect p (hit A) ≤ expect (shift x d) (hit A) := by
  have hB := proper_hit_bound 2 x hx A hA
  norm_num [ParityBalance.independentRetention] at hB
  have hpmin := hit_upper_min hp A
  have hn : 0≤expect p (hit A) :=
    sum_nonneg (fun S _ => mul_nonneg (hp.nonneg S) (by unfold hit; split <;> norm_num))
  have hcoeff : (7/10:ℝ)*expect p (hit A) ≤ (19/27:ℝ)*expect p (hit A) :=
    mul_le_mul_of_nonneg_right (by norm_num) hn
  unfold shift
  rw [expect_hit_proper_shift x (-d) hA, CorrelationGapFinite.productLaw_hit]
  exact (hcoeff.trans (mul_le_mul_of_nonneg_left hpmin (by norm_num))).trans hB

theorem nonfull_separation (j : Fin 41) (hj : j≠16)
    (x : RV) (hx : ∀ i,0≤x i ∧ x i≤1) (d : ℝ) (hd : Best x d)
    (p : Unrestricted) (hp : HasMarginals p x) :
    (7/10:ℝ)*expect p (rayPay j) ≤ expect (shift x d) (rayPay j) := by
  rcases binary_partition j with h | hn | ⟨m,hm,hk⟩
  · exact (hj h).elim
  · exact nonbinary_separation j hn x hx d hd p hp
  · have he : rayPay j = hit (maskSet m) := by
      unfold rayPay
      rw [funext hk,capInt_value]
      change maskRank (maskSet m) 1 = hit (maskSet m)
      exact maskRank_one _
    rw [he]
    exact proper_binary7 x hx d hd p hp _ (proper_masks_data m hm)

theorem ray_comparison (j : Fin 41) (x : RV) (hx : ∀ i, 0≤x i ∧ x i≤1)
    (d : ℝ) (hd : Best x d) (p : Unrestricted) (hp : HasMarginals p x) :
    ((11/16:ℝ)*expect p (rayPay j) ≤ expect (shift x d) (rayPay j)) ∧
    (0 < expect p (rayPay j) → (j≠16 ∨ ¬uniform4 x) →
      (11/16:ℝ)*expect p (rayPay j) < expect (shift x d) (rayPay j)) := by
  by_cases hj : j=16
  · subst j
    rw [full_ray_eq_hit]
    have hB := best_hit hx hd (univ : Finset I)
    have hP := hit_upper_min hp (univ : Finset I)
    refine ⟨(mul_le_mul_of_nonneg_left hP (by norm_num)).trans hB,?_⟩
    intro hp' hnot
    have hn := hnot.resolve_left (fun H => H rfl)
    have hs : 0<total x := by
      exact hp'.trans_le ((expect_hit_le_marginal_sum hp univ).trans_eq rfl)
    exact (mul_le_mul_of_nonneg_left hP (by norm_num)).trans_lt
      (best_full_strict hx hd hs hn)
  · have hh := nonfull_separation j hj x hx d hd p hp
    have h0 : 0≤expect p (rayPay j) :=
      sum_nonneg (fun S _ => mul_nonneg (hp.nonneg S) (rayPay_nonneg j S))
    refine ⟨(mul_le_mul_of_nonneg_right (by norm_num : (11/16:ℝ)≤7/10) h0).trans hh,?_⟩
    intro hpos _
    exact (mul_lt_mul_of_pos_right (by norm_num : (11/16:ℝ)<7/10) hpos).trans_le hh

#print axioms nonfull_separation
#print axioms nonbinary_separation
#print axioms ray_comparison
end
end MathProofs.ConcaveCoverage.Box
