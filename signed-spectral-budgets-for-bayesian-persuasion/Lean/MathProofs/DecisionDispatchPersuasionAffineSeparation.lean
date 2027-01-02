import MathProofs.DecisionDispatchPersuasionDualSeparation
import MathProofs.DecisionDispatchPersuasionCompactHull
namespace DecisionDispatch
open Set Finset
noncomputable section
/-- An infeasible ordinate below a compact convex moment graph has
an affine lower-price certificate. This allows endpoint means where a
supporting slope at the exact infimum need not be finite. -/
theorem persuasion_affine_separation (K:Set (ℝ×ℝ)) (KC:Convex ℝ K)
    (KK:IsCompact K) (y c b:ℝ) (yb:(y,b)∈K) (cb:c<b)
    (bad:(y,c)∉K):
    ∃ A D:ℝ,(∀ x∈K,A*x.1+D≤x.2) ∧ c<A*y+D:=by
  obtain ⟨f,u,low,high⟩:=geometric_hahn_banach_point_closed KC KK.isClosed bad
  let a:=f (0,1)
  let h:=f (1,0)
  have expansion (x:ℝ×ℝ):f x=h*x.1+a*x.2:=persuasion_pair_linear f x
  have L:=low
  have H:=high (y,b) yb
  rw [expansion] at L H
  have ap:0 < a:=by
    by_contra! N
    have E:=mul_le_mul_of_nonpos_left cb.le N
    change h*y+a*c<u at L
    change u<h*y+a*b at H
    linarith
  refine ⟨-h/a,u/a,?_,?_⟩
  · intro x hx
    have H:=high x hx
    rw [expansion] at H
    apply (le_of_lt (lt_of_mul_lt_mul_left _ ap.le))
    have T:a*((-h/a)*x.1+u/a)=u-h*x.1:=by field_simp [ap.ne'] <;> ring
    rw [T];linarith
  · apply (lt_of_mul_lt_mul_left _ ap.le)
    have T:a*((-h/a)*y+u/a)=u-h*y:=by field_simp [ap.ne'] <;> ring
    rw [T]
    change h*y+a*c<u at L
    linarith

/-- On a compact interval, the lower convex price envelope admits
arbitrarily near-exact affine certificates and its value is attained
by a point of the compact convex graph. -/
theorem persuasion_convex_price_minorant (l u:ℝ) (y:ℝ) (yl:l≤y) (yu:y≤u)
    (f:ℝ→ℝ) (fc:Continuous f) (c:ℝ)
    (bad:(y,c)∉convexHull ℝ ((fun x:ℝ=>(x,f x)) '' Icc l u))
    (cb:c<f y):
    ∃ A D:ℝ,(∀ x∈Icc l u,A*x+D≤f x) ∧ c<A*y+D:=by
  let S: Set (ℝ×ℝ):=(fun x:ℝ=>(x,f x)) '' Icc l u
  have ys:(y,f y)∈S:=⟨y,⟨yl,yu⟩,rfl⟩
  have K:IsCompact (convexHull ℝ S):=
    persuasion_compact_convexHull S (isCompact_Icc.image (continuous_id.prod_mk fc)) ⟨_,ys⟩
  obtain ⟨A,D,ad,H⟩:=persuasion_affine_separation (convexHull ℝ S) (convex_convexHull _ _) K
    y c (f y) (subset_convexHull _ _ ys) cb bad
  exact ⟨A,D,fun x hx=>ad (x,f x) (subset_convexHull _ _ ⟨x,hx,rfl⟩),H⟩
#print axioms persuasion_affine_separation
#print axioms persuasion_convex_price_minorant
end
end DecisionDispatch
