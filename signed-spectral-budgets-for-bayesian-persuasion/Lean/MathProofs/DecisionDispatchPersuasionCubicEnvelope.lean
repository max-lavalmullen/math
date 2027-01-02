import Mathlib
namespace DecisionDispatch
noncomputable section
/-- Oriented cubic spectral price and its affine tangent. -/
def persuasionCubic (d x:ℝ):ℝ:=x^2*(1-d*x)
def persuasionCubicTangent (d y x:ℝ):ℝ:=
  persuasionCubic d y+(2*y-3*d*y^2)*(x-y)

theorem persuasion_cubic_tangent_gap (d x y:ℝ):
    persuasionCubic d x-persuasionCubicTangent d y x=(x-y)^2*(1-d*(x+2*y)):=by
  unfold persuasionCubicTangent persuasionCubic;ring

/-- A single exact affine minorant on the full two-sided state interval.
The upper endpoint suffices to check a tangent at any candidate y. -/
theorem persuasion_cubic_tangent_valid (d p x y:ℝ) (dn:0≤d) (xp:x≤p)
    (H:d*(p+2*y)≤1):
    persuasionCubicTangent d y x≤persuasionCubic d x:=by
  have K: d*(x+2*y)≤1:=(mul_le_mul_of_nonneg_left (by linarith) dn).trans H
  have G:=persuasion_cubic_tangent_gap d x y
  have N:0≤(x-y)^2*(1-d*(x+2*y)):=mul_nonneg (sq_nonneg _) (sub_nonneg.mpr K)
  linarith

/-- At the tangent/chord junction the endpoint touches the very same affine
minorant. Its ordinate at every intermediate posterior is achieved by a
binary distribution on junction and endpoint. -/
theorem persuasion_cubic_chord_exact (d p r y:ℝ)
    (rp:r<p) (ry:r≤y) (yp:y≤p) (H:d*(p+2*r)=1):
    let a:ℝ:=(p-y)/(p-r)
    let b:ℝ:=(y-r)/(p-r)
    0≤a ∧ 0≤b ∧ a+b=1 ∧ a*r+b*p=y ∧
    a*persuasionCubic d r+b*persuasionCubic d p=persuasionCubicTangent d r y:=by
  dsimp
  have h0:p-r≠0:=sub_ne_zero.mpr (ne_of_gt rp)
  have T:persuasionCubic d p=persuasionCubicTangent d r p:=by
    have G:=persuasion_cubic_tangent_gap d p r
    rw [H,sub_self,mul_zero] at G
    linarith
  refine ⟨div_nonneg (sub_nonneg.mpr yp) (sub_nonneg.mpr rp.le),
    div_nonneg (sub_nonneg.mpr ry) (sub_nonneg.mpr rp.le),?_,?_,?_⟩
  · field_simp [h0] <;> ring
  · field_simp [h0] <;> ring
  · rw [T];unfold persuasionCubicTangent
    field_simp [h0] <;> ring

/-- Exact two-atom attainment above the junction and point attainment below.
This is the lower convex envelope certificate at every posterior location. -/
theorem persuasion_cubic_envelope (d p y:ℝ) (dn:0≤d) (dp:0≤p)
    (yp:y≤p) (H:d*p≤1):
    ∃ r:ℝ, r≤y ∧
      (∀ x:ℝ,x≤p → persuasionCubicTangent d r x≤persuasionCubic d x) ∧
      ∃ a b:ℝ, 0≤a ∧ 0≤b ∧ a+b=1 ∧ a*r+b*p=y ∧
      a*persuasionCubic d r+b*persuasionCubic d p=persuasionCubicTangent d r y:=by
  by_cases E:d*(p+2*y)≤1
  · refine ⟨y,le_rfl,fun x hx=>persuasion_cubic_tangent_valid d p x y dn hx E,1,0,by norm_num,le_rfl,by ring,by ring,?_⟩
    unfold persuasionCubicTangent;ring
  have d0:0<d:=lt_of_le_of_ne dn (by intro Z;subst d;norm_num at E)
  let r:ℝ:=(1/d-p)/2
  have R:d*(p+2*r)=1:=by unfold r;field_simp [ne_of_gt d0];ring
  have ry:r<y:=by
    by_contra! N
    have L:d*(p+2*y)≤d*(p+2*r):=mul_le_mul_of_nonneg_left (by linarith) dn
    exact E (L.trans R.le)
  obtain ⟨an,bn,S,M,V⟩:=persuasion_cubic_chord_exact d p r y (ry.trans_le yp) ry.le yp R
  exact ⟨r,ry.le,fun x hx=>persuasion_cubic_tangent_valid d p x r dn hx R.le,
    _,_,an,bn,S,M,V⟩
#print axioms persuasion_cubic_tangent_gap
#print axioms persuasion_cubic_tangent_valid
#print axioms persuasion_cubic_chord_exact
#print axioms persuasion_cubic_envelope
end
end DecisionDispatch
