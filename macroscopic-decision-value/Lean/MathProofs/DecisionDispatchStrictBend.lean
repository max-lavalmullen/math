import MathProofs.DecisionDispatchExactValue
import MathProofs.DecisionDispatchStrictHull
namespace DecisionDispatch
open Finset
noncomputable section
/-- For any three magnitudes a < b = n-2 < n, the middle score lies
strictly above the chord of the outer two points in the squared-magnitude
coordinate, as long as the query is less than half correct. -/
theorem low_feedback_strict_bend (n r d a:ℝ) (hn:4≤n) (ha:0≤a) (ha1:a≤1)
    (hr:0≤r) (hd:0≤d) (mass:d+n*r=1) (hq:d+r<1/2):
    (n^2-a^2)*sliceScore n r d (n-2)>
      (n^2-(n-2)^2)*sliceScore n r d a+((n-2)^2-a^2)*sliceScore n r d n := by
  have np:0<n:=by linarith
  have an:a≤n:=by linarith
  have bn:0≤n-2:=by linarith
  have bnd:n-2≤n:=by linarith
  have hbd:d<r*(n-2):=by nlinarith
  have S: sliceScore n r d n=1:=by
    rw [slice_score_identity n r d n np hr hd np.le le_rfl mass]
    have A:n/n=1:=div_self np.ne'
    have B:d+r*n^2/n=1:=by field_simp; nlinarith [congrArg (fun x:ℝ=>x*n) mass]
    rw [A,B,max_self]
  have B: sliceScore n r d (n-2)=(n-2)/n:=by
    rw [slice_score_identity n r d _ np hr hd bn bnd mass,max_eq_left]
    apply (le_div_iff₀ np).mpr
    have C:0≤(n-(n-2))*(r*(n-2)-d):=mul_nonneg (by linarith) (sub_nonneg.mpr hbd.le)
    rw [add_mul,div_mul_cancel₀ _ np.ne']
    nlinarith [congrArg (fun x:ℝ=>x*(n-2)) mass]
  rw [S,B,slice_score_identity n r d a np hr hd ha an mass]
  rcases le_total (a/n) (d+r*a^2/n) with h|h
  · rw [max_eq_right h]
    have pos:0<n^2-a^2:=by nlinarith
    have diff:0<(n-2)/n-(d+r*(n-2)^2/n):=by
      have C:0<(n-(n-2))*(r*(n-2)-d):=mul_pos (by linarith) (sub_pos.mpr hbd)
      apply (sub_pos.mpr)
      apply (lt_div_iff₀ np).mpr
      rw [add_mul,div_mul_cancel₀ _ np.ne']
      nlinarith [congrArg (fun x:ℝ=>x*(n-2)) mass]
    have E:(n^2-a^2)*(d+r*(n-2)^2/n)=
        (n^2-(n-2)^2)*(d+r*a^2/n)+((n-2)^2-a^2)*1:=by
      have C:d+r*n^2/n=1:=by field_simp; nlinarith [congrArg (fun x:ℝ=>x*n) mass]
      calc
        _ = (n^2-(n-2)^2)*(d+r*a^2/n)+((n-2)^2-a^2)*(d+r*n^2/n):=by ring
        _ = _ := by rw [C]
    have H:=mul_pos pos diff
    nlinarith
  · rw [max_eq_left h]
    have P:0<(n-a)*(n-2-a)*(n-(n-2)):=mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
    have R:(n^2-a^2)*((n-2)/n)-((n^2-(n-2)^2)*(a/n)+((n-2)^2-a^2)*1)
      =(n-a)*(n-2-a)*(n-(n-2))/n:=by field_simp;ring
    have T:=div_pos P np
    rw [←R] at T
    linarith
variable {J:Type} [Fintype J] [DecidableEq J]
theorem facts_not_affine (r d:ℝ) (hn:4≤Fintype.card J) (hr:0≤r) (hd:0≤d)
    (mass:d+(Fintype.card J:ℝ)*r=1) (hq:d+r<1/2) (B:ℝ):
    ¬∃ t:ℝ,∀ x:J→Bool,factScore r d x=B+t*(factSquare x-(Fintype.card J:ℝ)) := by
  rintro ⟨t,H⟩
  let n:ℕ:=Fintype.card J
  have N:4≤(n:ℝ):=by exact_mod_cast hn
  obtain ⟨x,hx⟩:=magnitude_of_subset (J:=J) (n/2) (Nat.div_le_self n 2)
  obtain ⟨y,hy⟩:=magnitude_of_subset (J:=J) 1 (by omega)
  obtain ⟨z,hz⟩:=magnitude_of_subset (J:=J) 0 (Nat.zero_le n)
  have X:factMagnitude x=(n%2:ℕ):=by
    rw [hx]
    have A:n=2*(n/2)+n%2:=by omega
    have AA:(n:ℝ)=2*((n/2:ℕ):ℝ)+(n%2:ℕ):=by exact_mod_cast A
    rw [show (n:ℝ)-2*((n/2:ℕ):ℝ)=(n%2:ℕ) by linarith,abs_of_nonneg (by positivity)]
  have Y:factMagnitude y=(n:ℝ)-2:=by rw [hy];push_cast;rw [abs_of_nonneg (by linarith)];dsimp [n];ring
  have Z:factMagnitude z=(n:ℝ):=by simpa using hz
  have A1:(n%2:ℕ)≤1:=by omega
  have A2:((n%2:ℕ):ℝ)≤1:=by exact_mod_cast A1
  have C:=low_feedback_strict_bend (n:ℝ) r d (n%2:ℕ) N (by positivity) A2 hr hd mass hq
  have Hx:=H x;have Hy:=H y;have Hz:=H z
  unfold factScore factSquare at Hx Hy Hz
  rw [X] at Hx;rw [Y] at Hy;rw [Z] at Hz
  change sliceScore (n:ℝ) r d (n%2:ℕ)=_ at Hx
  change sliceScore (n:ℝ) r d ((n:ℝ)-2)=_ at Hy
  change sliceScore (n:ℝ) r d (n:ℝ)=_ at Hz
  rw [Hx,Hy,Hz] at C
  ring_nf at C
  linarith
#print axioms low_feedback_strict_bend
#print axioms facts_not_affine
end
end DecisionDispatch
