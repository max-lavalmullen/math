import MathProofs.OrderValueSharpGlobal.Core.ShoulderMiddlePoint
namespace SharpIntervals
open OrderValue
open scoped BigOperators
open Finset
noncomputable section

/-- Linear interpolation between the two shoulders controls all
1-Lipschitz tests by twice the distance to the binary support. -/
theorem shoulder_interpolation_point {a c t : ℝ} (h : a<c) (f : ℝ→ℝ)
    (lip : ∀ s t, |f s-f t|≤|s-t|) :
    |f t-(f a+(f c-f a)/(c-a)*(t-a))|≤2*min |t-a| |t-c| := by
  let L (s:ℝ):=f a+(f c-f a)/(c-a)*(s-a)
  have hc : 0<c-a := sub_pos.mpr h
  have K : |(f c-f a)/(c-a)|≤1 := by
    rw [abs_div,abs_of_pos hc]
    apply (div_le_one hc).2
    simpa only [abs_of_pos hc] using lip c a
  have LL (s t : ℝ) : |L s-L t|≤|s-t| := by
    dsimp [L]
    rw [show f a+(f c-f a)/(c-a)*(s-a)-(f a+(f c-f a)/(c-a)*(t-a)) =
      (f c-f a)/(c-a)*(s-t) by ring,abs_mul]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right K (abs_nonneg (s-t))
  have A : L a=f a := by simp [L]
  have C : L c=f c := by dsimp [L]; field_simp [hc.ne'] <;> ring
  have T (s : ℝ) (hs : L s=f s) : |f t-L t|≤2*|t-s| := by
    have H := abs_sub_le (f t) (f s) (L t)
    have G := LL s t
    rw [hs,abs_sub_comm s t] at G
    linarith only [H,G,lip t s]
  rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ)≤2)]
  exact le_min (T a A) (T c C)

theorem shoulder_interpolation_finite {n : ℕ} (Y : Law n) {a c : ℝ}
    (h : a<c) (f : ℝ→ℝ) (lip : ∀ s t, |f s-f t|≤|s-t|) :
    |(∑ i,Y.p i*f (Y.x i))-
      ((1-(mu Y-a)/(c-a))*f a+((mu Y-a)/(c-a))*f c)|≤
      2*(∑ i,Y.p i*min |Y.x i-a| |Y.x i-c|) := by
  let L (s:ℝ):=f a+(f c-f a)/(c-a)*(s-a)
  have S : (∑ i,Y.p i*L (Y.x i)) =
      (1-(mu Y-a)/(c-a))*f a+((mu Y-a)/(c-a))*f c := by
    let K:=(f c-f a)/(c-a)
    have E (i : Fin n) : Y.p i*L (Y.x i)=Y.p i*(f a-K*a)+K*(Y.p i*Y.x i) := by
      dsimp [L,K]
      ring
    simp_rw [E]
    rw [sum_add_distrib,←sum_mul,Y.mass,one_mul,←mul_sum]
    change f a-K*a+K*mu Y=_
    dsimp [K]
    ring
  rw [←S,←sum_sub_distrib]
  calc
    _ ≤ ∑ i,|Y.p i*f (Y.x i)-Y.p i*L (Y.x i)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i,2*(Y.p i*min |Y.x i-a| |Y.x i-c|) := by
      apply sum_le_sum
      intro i _
      rw [←mul_sub,abs_mul,abs_of_nonneg (Y.pp i)]
      have Q := mul_le_mul_of_nonneg_left (shoulder_interpolation_point (t:=Y.x i) h f lip) (Y.pp i)
      change Y.p i*|f (Y.x i)-L (Y.x i)|≤_ at Q
      nlinarith only [Q]
    _ = _ := by rw [←mul_sum]

/-- The expected distance to two-point support is itself exactly determined
by a finite panel of stop values, allowing an integrable transfer. -/
theorem shoulder_distance_stage_point {a c t : ℝ} (h : a<c) :
    min |t-a| |t-c| =
       2*max t a-2*max t ((a+c)/2)+2*max t c-t-c := by
  rcases le_total t a with q|q
  · have H : t≤(a+c)/2 := by linarith
    have H' : t≤c := by linarith
    rw [abs_of_nonpos (sub_nonpos.mpr q),abs_of_nonpos (sub_nonpos.mpr H'),
      min_eq_left (by linarith : -(t-a)≤-(t-c)),max_eq_right q,max_eq_right H,max_eq_right H']
    ring
  · rcases le_total t ((a+c)/2) with r|r
    · have H : t≤c := by linarith
      rw [abs_of_nonneg (sub_nonneg.mpr q),abs_of_nonpos (sub_nonpos.mpr H),
        min_eq_left (by linarith : t-a≤-(t-c)),max_eq_left q,max_eq_right r,max_eq_right H]
      ring
    · rcases le_total t c with s|s
      · rw [abs_of_nonneg (sub_nonneg.mpr q),abs_of_nonpos (sub_nonpos.mpr s),
          min_eq_right (by linarith : -(t-c)≤t-a),max_eq_left q,max_eq_left r,max_eq_right s]
        ring
      · rw [abs_of_nonneg (sub_nonneg.mpr q),abs_of_nonneg (sub_nonneg.mpr s),
          min_eq_right (by linarith : t-c≤t-a),max_eq_left q,max_eq_left r,max_eq_left s]
        ring

#print axioms shoulder_interpolation_point
#print axioms shoulder_interpolation_finite
#print axioms shoulder_distance_stage_point
end
end SharpIntervals
