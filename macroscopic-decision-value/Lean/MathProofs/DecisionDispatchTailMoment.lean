import MathProofs.DecisionDispatchNoisySlice
namespace DecisionDispatch
open Finset
noncomputable section
def excess (n r d k:ℝ):ℝ := (n-k)*max (r*k-d) 0/n
/-- Sharp one-moment excess reduction on finite parity support.
If the best positive excess per adjusted square is at a magnitude above
the target moment, mixing it with the minimum magnitude attains the bound. -/
theorem excess_moment_bound {Ω:Type} [Fintype Ω] (p k:Ω→ℝ) (n r d a M:ℝ)
    (hn:0<n) (hr:0≤r) (hd:0≤d) (mass:d+n*r=1)
    (pn:∀ x,0≤p x) (ps:∑ x,p x=1)
    (moment:∑ x,p x*(k x)^2=n)
    (hk:∀ x,0≤k x) (hkn:∀ x,k x≤n)
    (bound:∀ x,excess n r d (k x)≤M*((k x)^2-a^2)) :
    (∑ x,p x*sliceScore n r d (k x))≤d+r+M*(n-a^2) := by
  have H (x:Ω):sliceScore n r d (k x)≤d+r*(k x)^2/n+M*((k x)^2-a^2) := by
    rw [slice_excess n r d _ hn hr hd (hk x) (hkn x) mass]
    have B:=bound x
    unfold excess at B
    linarith
  calc
    _ ≤ ∑ x,p x*(d+r*(k x)^2/n+M*((k x)^2-a^2)) :=
      sum_le_sum fun x _=>mul_le_mul_of_nonneg_left (H x) (pn x)
    _ = _ :=by
      have B0 : (∑ x,p x*d)=d:=by rw [←sum_mul,ps,one_mul]
      have B1 : (∑ x,p x*(r*(k x)^2/n))=r := by
        calc
          _ = ∑ x,(r*(p x*(k x)^2))/n := by apply sum_congr rfl;intro x _;ring
          _ = _ := by rw [←sum_div,←mul_sum,moment,mul_div_cancel_right₀ _ hn.ne']
      have B2 : (∑ x,p x*(M*((k x)^2-a^2)))=M*(n-a^2) := by
        calc
          _ = ∑ x,M*(p x*(k x)^2-p x*a^2) := by apply sum_congr rfl;intro x _;ring
          _ = _ := by rw [←mul_sum,sum_sub_distrib,moment,←sum_mul,ps,one_mul]
      simp_rw [mul_add,sum_add_distrib]
      rw [B0,B1,B2]
/-- Exact attainable two-magnitude law with prescribed square moment. -/
theorem two_magnitude_excess_value (n r d a b:ℝ)
    (hn:0<n) (hr:0≤r) (hd:0≤d) (mass:d+n*r=1)
    (ha:0≤a) (hab:a<b) (hbn:b≤n) (ha2:a^2≤n) (hb2:n≤b^2)
    (alow:r*a≤d):
    let w := (n-a^2)/(b^2-a^2)
    0≤w ∧ w≤1 ∧
      (1-w)*a^2+w*b^2=n ∧
      (1-w)*sliceScore n r d a+w*sliceScore n r d b =
      d+r+w*excess n r d b := by
  dsimp
  let w:ℝ:=(n-a^2)/(b^2-a^2)
  have den:0<b^2-a^2:=by nlinarith [mul_pos (sub_pos.mpr hab) (show 0<b+a by linarith)]
  have wn:0≤w:=div_nonneg (sub_nonneg.mpr ha2) den.le
  have w1:w≤1:=(div_le_iff₀ den).2 (by linarith)
  have H:(1-w)*a^2+w*b^2=n:=by unfold w;field_simp <;> ring
  change 0≤w ∧ w≤1 ∧ (1-w)*a^2+w*b^2=n ∧
    (1-w)*sliceScore n r d a+w*sliceScore n r d b=d+r+w*excess n r d b
  refine ⟨wn,w1,H,?_⟩
  rw [slice_excess n r d a hn hr hd ha (hab.le.trans hbn) mass,
      slice_excess n r d b hn hr hd (ha.trans hab.le) hbn mass,
      max_eq_right (sub_nonpos.mpr alow),mul_zero,zero_div,add_zero]
  unfold excess
  calc
    _ =d+r*((1-w)*a^2+w*b^2)/n+w*((n-b)*max (r*b-d) 0/n):=by ring
    _ =_:=by rw [H,mul_div_cancel_right₀ _ hn.ne']
#print axioms excess_moment_bound
#print axioms two_magnitude_excess_value
end
end DecisionDispatch
