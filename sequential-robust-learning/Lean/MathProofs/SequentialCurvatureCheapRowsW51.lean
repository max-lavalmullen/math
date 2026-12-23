import MathProofs.SequentialNarrowCurvatureReplayW47

open Set
namespace MathProofs.SequentialRobustLearning
open DyadicBox
noncomputable section
set_option maxHeartbeats 4000000

theorem positive_compositeNode_w51 {d : ℝ} (hd : 0 ≤ d) {n : ℕ} (q : QNode n) :
    0 ≤ compositeNode 0 d n q :=
  (panelNode_mem hd (Nat.zero_lt_of_lt q.1.isLt) q.1.isLt
    (show (if q.2.2 then positivePanelNode q.2.1 else -positivePanelNode q.2.1) ∈ Icc (-1:ℝ) 1 by
      split
      · exact positivePanelNode_mem _
      · exact negativePanelNode_mem _)).1

theorem nonnegative_compositeWeight_w51 {d : ℝ} (hd : 0 ≤ d) {n : ℕ} (q : QNode n) :
    0 ≤ compositeWeight 0 d n q := by
  unfold compositeWeight
  exact mul_nonneg (div_nonneg (div_nonneg (by simpa using hd) (Nat.cast_nonneg n)) (by norm_num))
    (positivePanelWeight_pos q.2.1).le

def curvatureObsMassW51 (d : ℝ) (n : ℕ) : ℝ :=
  ∑ q : QNode n, compositeWeight 0 d n q *
    (compositeNode 0 d n q * phi (compositeNode 0 d n q))

def curvatureObsBoxW51 (C : ShiftObsCachedW40) : DyadicBox :=
  C.weight.mul (C.z.mul C.gaussian)

theorem curvature_obs_mass_of_cache_w51 {n : ℕ} (C : QNode n → ShiftObsCachedW40)
    (hC : ∀ q, narrowObsCachedAtW47 n q = some (C q)) :
    curvatureObsMassW51 4 n ≤ ∑ q, (curvatureObsBoxW51 (C q)).upper := by
  unfold curvatureObsMassW51
  apply Finset.sum_le_sum
  intro q _
  obtain ⟨hz,hw,hg⟩ := narrowObsCachedAt_parts_w47 (hC q)
  have hZ : (C q).z.Holds (compositeNode 0 4 n q) := by
    rw [hz]
    simpa [quadNodeQ_cast] using holds_ratBox (quadNodeQ 0 4 n q)
  have hW : (C q).weight.Holds (compositeWeight 0 4 n q) := by
    rw [hw]
    simpa [quadWeightQ_cast] using holds_ratBox (quadWeightQ 0 4 n q)
  exact (holds_mul hW (holds_mul hZ (fastPhi_sound fineExp_sound_w38 hZ hg))).2

theorem curvature_obs_mass_nonneg_w51 {d : ℝ} (hd : 0 ≤ d) (n : ℕ) :
    0 ≤ curvatureObsMassW51 d n := by
  unfold curvatureObsMassW51
  exact Finset.sum_nonneg fun q _ ↦ mul_nonneg (nonnegative_compositeWeight_w51 hd q)
    (mul_nonneg (positive_compositeNode_w51 hd q) (phi_pos _).le)

def curvatureInnerW51 (d : ℝ) (n : ℕ) (a b w u : ℝ) : ℝ :=
  ∑ q : QNode n, compositeWeight 0 d n q *
    shiftedFixedStateFirstW39 a b w u (compositeNode 0 d n q)

/-- A certified lower bound for a whole observation row without evaluating
    either logistic weight at any of the observation nodes for that time. -/
theorem curvature_inner_lower_w51 {d a b w u S : ℝ} {n : ℕ}
    (hd : 0 ≤ d) (hb : 0 ≤ b) (hu : 0 ≤ u) (hw : w ∈ Ioo 0 1)
    (hMass : curvatureObsMassW51 d n ≤ S) :
    -(2*b*u^4*S) ≤ curvatureInnerW51 d n a b w u := by
  let C := 2*b*u^4
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have h1 : -(C*S) ≤ -(C*curvatureObsMassW51 d n) :=
    neg_le_neg (mul_le_mul_of_nonneg_left hMass hC)
  apply h1.trans
  unfold curvatureObsMassW51 curvatureInnerW51
  rw [← neg_mul, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro q _
  let z := compositeNode 0 d n q
  let t := compositeWeight 0 d n q
  have hpoint := (abs_le.mp (shiftedFixedFirst_time_weight_bound_w47 (a:=a) hb hu
    (positive_compositeNode_w51 hd q) hw)).1
  have hq := mul_le_mul_of_nonneg_left hpoint (nonnegative_compositeWeight_w51 hd q)
  change -C*(t*(z*phi z)) ≤ t*shiftedFixedStateFirstW39 a b w u z
  calc
    _ = t*(-(C*(z*phi z))) := by ring
    _ ≤ _ := hq

def curvatureCheapTimeBoxW51 (n : ℕ) (p : QNode n) : DyadicBox :=
  let U := ratBox (quadNodeQ 0 1 n p)
  let V := ratBox (quadWeightQ 0 1 n p)
  ((ratio 1106 625).mul (V.mul (U.squareBox.squareBox))).neg

/-- The cheap row's lower endpoint can replace the expensive scalar row without
    changing the quadrature, strength slab, or integration error argument. -/
theorem curvature_cheap_time_lower_w51 {d a b w : ℝ} {nx ny : ℕ}
    (hd : 0 ≤ d) (hb : b ∈ Icc (0:ℝ) (2212/1000)) (hw : w ∈ Ioo 0 1)
    (hMass : curvatureObsMassW51 d ny ≤ 2/5) (p : QNode nx) :
    (curvatureCheapTimeBoxW51 nx p).lower ≤ compositeWeight 0 1 nx p *
      curvatureInnerW51 d ny a b w (compositeNode 0 1 nx p) := by
  let u := compositeNode 0 1 nx p
  let t := compositeWeight 0 1 nx p
  have hu : 0 ≤ u := positive_compositeNode_w51 (by norm_num) p
  have ht : 0 ≤ t := nonnegative_compositeWeight_w51 (by norm_num) p
  have hU : (ratBox (quadNodeQ 0 1 nx p)).Holds u := by
    simpa [u,quadNodeQ_cast] using holds_ratBox (quadNodeQ 0 1 nx p)
  have hT : (ratBox (quadWeightQ 0 1 nx p)).Holds t := by
    simpa [t,quadWeightQ_cast] using holds_ratBox (quadWeightQ 0 1 nx p)
  have hH := (holds_neg (holds_mul (holds_ratio 1106 625 (by decide)) (holds_mul hT
    (holds_squareBox (holds_squareBox hU))))).1
  have hL := curvature_inner_lower_w51 (a:=a) (b:=b) (w:=w) (u:=u) hd hb.1 hu hw hMass
  have hcoef : 2*b*(2/5) ≤ (1106:ℝ)/625 := by linarith only [hb.2]
  have hprod := mul_le_mul_of_nonneg_right hcoef (mul_nonneg ht (pow_nonneg hu 4))
  have hwL := mul_le_mul_of_nonneg_left hL ht
  change (curvatureCheapTimeBoxW51 nx p).lower ≤ t*curvatureInnerW51 d ny a b w u
  calc
    _ ≤ -((1106:ℝ)/625*(t*((u^2)^2))) := hH
    _ = -((1106:ℝ)/625*(t*u^4)) := by ring
    _ ≤ -(2*b*(2/5)*(t*u^4)) := neg_le_neg hprod
    _ = t*(-(2*b*u^4*(2/5))) := by ring
    _ ≤ _ := hwL

/-- Allows the same tensor quadrature proof to combine detailed cells with bounds
    proved by another method. -/
theorem tensor_curvature_lower_of_mixed_rows_w51 {d a b w : ℝ} {nx ny : ℕ}
    (L : QNode nx → ℝ) (hL : ∀ p,
      L p ≤ compositeWeight 0 1 nx p *
        curvatureInnerW51 d ny a b w (compositeNode 0 1 nx p)) :
    (∑ p, L p) ≤ compositePanelRule 0 1 nx
      (fun u ↦ compositePanelRule 0 d ny (shiftedFixedStateFirstW39 a b w u)) := by
  simp_rw [compositePanelRule_eq_sum]
  exact Finset.sum_le_sum fun p _ ↦ hL p

#print axioms curvature_obs_mass_of_cache_w51
#print axioms curvature_cheap_time_lower_w51
#print axioms tensor_curvature_lower_of_mixed_rows_w51
end
end MathProofs.SequentialRobustLearning
