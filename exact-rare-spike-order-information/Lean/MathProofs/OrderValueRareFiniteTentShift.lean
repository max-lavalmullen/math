import MathProofs.OrderValueRareActualEnvelope

namespace OrderValue
open scoped BigOperators
open Finset
noncomputable section

lemma rare_tent_point_shift {t z e : ℝ} (e0 : 0≤e) :
    min (max 0 t) (max 0 (z-e)) ≤ min (max 0 t) (max 0 z) ∧
      min (max 0 t) (max 0 z) ≤ min (max 0 t) (max 0 (z-e))+e := by
  have mz : max 0 (z-e)≤max 0 z := max_le_max le_rfl (by linarith only [e0])
  have zm : max 0 z≤max 0 (z-e)+e :=
    max_le (by linarith only [le_max_left (0:ℝ) (z-e),e0])
      (by linarith only [le_max_right (0:ℝ) (z-e)])
  refine ⟨le_min (min_le_left _ _) ((min_le_right _ _).trans mz),?_⟩
  rcases le_total (max 0 t) (max 0 (z-e)) with h | h
  · rw [min_eq_left h]
    linarith only [min_le_left (max 0 t) (max 0 z),e0]
  · rw [min_eq_right h]
    exact (min_le_right _ _).trans zm

lemma rare_tent_shift {n : ℕ} (Y : Law n) (a e : ℝ) (e0 : 0≤e) :
    tailTent Y (a-e)≤tailTent Y a ∧ tailTent Y a≤tailTent Y (a-e)+e := by
  have hh i := rare_tent_point_shift (t:=Y.x i-1) (z:=1+a-Y.x i) e0
  have eq i : 1+(a-e)-Y.x i=1+a-Y.x i-e := by ring
  constructor
  · unfold tailTent
    apply sum_le_sum
    intro i _
    rw [eq i]
    exact mul_le_mul_of_nonneg_left (hh i).1 (Y.pp i)
  · let v (t : ℝ) (i : Fin n) := min (max 0 (Y.x i-1)) (max 0 (1+t-Y.x i))
    change (∑ i,Y.p i*v a i)≤(∑ i,Y.p i*v (a-e) i)+e
    calc
      _ ≤ ∑ i,(Y.p i*v (a-e) i+Y.p i*e) := by
        apply sum_le_sum
        intro i _
        dsimp [v]
        rw [eq i,←mul_add]
        exact mul_le_mul_of_nonneg_left (hh i).2 (Y.pp i)
      _ = _ := by rw [sum_add_distrib,←sum_mul,Y.mass,one_mul]

/-- On the central window the finite tent weight remains close to the
affine-limit coordinate, uniformly in the shoulder law. -/
theorem rare_finite_tent_weight_shift {n : ℕ} (Y : Law n) {a e : ℝ}
    (a0 : 2/5≤a) (a1 : a≤1) (e0 : 0≤e) (e1 : e≤1/100) :
    |finiteSpikeTentWeight Y a e-2*tailTent Y a/a|≤6*e := by
  let p := 2*tailTent Y a/a
  let pe := finiteSpikeTentWeight Y a e
  have ap : 0<a := by linarith only [a0]
  have dp : 0<a-e := by linarith only [a0,e1]
  have d3 : (1/3:ℝ)≤a-e := by linarith only [a0,e1]
  obtain ⟨_,q1,t0,_,ta,_,_⟩ := tail_summary Y a ap.le a1
  have pp : 0≤p := div_nonneg (by linarith only [t0]) ap.le
  have p1 : p≤1 := (div_le_iff₀ ap).mpr (by
    have Q := mul_le_mul_of_nonneg_right q1 ap.le
    linarith only [Q,ta])
  have P : p*a=2*tailTent Y a := div_mul_cancel₀ _ ap.ne'
  have Pe : pe*(a-e)=2*tailTent Y (a-e) := div_mul_cancel₀ _ dp.ne'
  obtain ⟨lo,hi⟩ := rare_tent_shift Y a e e0
  have E := mul_le_mul_of_nonneg_left p1 e0
  have B := mul_nonneg e0 pp
  have T := mul_le_mul_of_nonneg_left d3 (mul_nonneg (by norm_num : (0:ℝ)≤6) e0)
  change |pe-p|≤6*e
  apply abs_le.mpr
  constructor
  · by_contra! bad
    have bad' := mul_lt_mul_of_pos_right bad dp
    nlinarith only [P,Pe,hi,B,T,bad']
  · by_contra! bad
    have bad' := mul_lt_mul_of_pos_right bad dp
    nlinarith only [P,Pe,lo,E,T,e0,bad']

#print axioms rare_finite_tent_weight_shift
end
end OrderValue
