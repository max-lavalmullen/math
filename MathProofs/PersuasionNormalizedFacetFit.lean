import MathProofs.PersuasionOrientedFacetFit

/-! Normalize the fitted graph's normal in max norm exactly as in the
template procedure. The normalization and orientation preserve the
uniform horizon error on the bounded likelihood chart. -/
namespace JointPriorBiasPersuasion
open Set
open scoped BigOperators
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

def graphFacetNormal (v : I → ℝ) (pivot i : I) : ℝ :=
  if i=pivot then 1 else -v i

def graphFacetScale (v : I → ℝ) (pivot : I) : ℝ :=
  ‖graphFacetNormal v pivot‖

theorem graphFacetScale_ge_one (v : I → ℝ) (pivot : I) :
    1≤graphFacetScale v pivot := by
  have h := norm_le_pi_norm (graphFacetNormal v pivot) pivot
  have he : graphFacetNormal v pivot pivot=(1:ℝ) := if_pos rfl
  rw [he,norm_one] at h
  exact h

theorem graphFacetScale_diff (v w : I → ℝ) (pivot : I) :
    |graphFacetScale v pivot-graphFacetScale w pivot|≤‖v-w‖ := by
  unfold graphFacetScale
  refine (abs_norm_sub_norm_le _ _).trans ?_
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg (v-w))).2
  intro i
  change ‖graphFacetNormal v pivot i-graphFacetNormal w pivot i‖≤‖v-w‖
  by_cases hi : i=pivot
  · simp [graphFacetNormal,hi]
  · rw [graphFacetNormal,graphFacetNormal,if_neg hi,if_neg hi,
        show -v i - -w i = -(v i-w i) by ring,norm_neg]
    exact norm_le_pi_norm (v-w) i

theorem original_facet_residual_bound (w : I → ℝ) (pivot : I) (x : I → ℝ)
    (hx : (∀ i, 0≤x i) ∧ ∑ i,x i≤1) :
    |facetResidual w pivot x|≤1+2*‖w‖ := by
  have h0 : facetResidual (fun _ : I ↦ 0) pivot x=x pivot := by
    change x pivot-(0+∑ i,(if i=pivot then 0 else (0:ℝ))*x i)=x pivot
    simp
  have h := facetResidual_uniform_error w (fun _ ↦ 0) pivot x hx
  rw [h0,show w-(fun _ : I ↦ (0:ℝ))=w by funext i; simp] at h
  have hP := (Finset.single_le_sum (fun j _ ↦ hx.1 j) (Finset.mem_univ pivot)).trans hx.2
  have ht := (abs_add_le (facetResidual w pivot x-x pivot) (x pivot))
  rw [sub_add_cancel,abs_of_nonneg (hx.1 pivot)] at ht
  linarith

def orientedNormalizedFacet (v : I → ℝ) (pivot : I) (seed x : I → ℝ) : ℝ :=
  if 0 < facetResidual v pivot seed
  then facetResidual v pivot x/graphFacetScale v pivot
  else -(facetResidual v pivot x/graphFacetScale v pivot)

theorem orientedNormalizedFacet_error (v w : I → ℝ) (pivot : I) (seed x : I → ℝ)
    (hs : (∀ i, 0≤seed i) ∧ ∑ i,seed i≤1)
    (hx : (∀ i, 0≤x i) ∧ ∑ i,x i≤1)
    (hstable : 2*‖v-w‖ < |facetResidual w pivot seed|) :
    |orientedNormalizedFacet v pivot seed x-orientedNormalizedFacet w pivot seed x|≤
      (3+2*‖w‖)*‖v-w‖ := by
  let s := graphFacetScale v pivot
  let t := graphFacetScale w pivot
  let A := facetResidual v pivot x
  let B := facetResidual w pivot x
  let δ := ‖v-w‖
  have hs1 : 1≤s := graphFacetScale_ge_one v pivot
  have ht1 : 1≤t := graphFacetScale_ge_one w pivot
  have hs0 : 0<s := zero_lt_one.trans_le hs1
  have ht0 : 0<t := zero_lt_one.trans_le ht1
  have hst : 1≤s*t := one_le_mul_of_one_le_of_one_le hs1 ht1
  have hsplit : A/s-B/t=(A-B)/s+B*(t-s)/(s*t) := by
    field_simp [hs0.ne',ht0.ne'] <;> ring
  have hA : |A-B|≤2*δ := facetResidual_uniform_error v w pivot x hx
  have hB : |B|≤1+2*‖w‖ := original_facet_residual_bound w pivot x hx
  have hD : |t-s|≤δ := by simpa [abs_sub_comm,s,t,δ] using graphFacetScale_diff v w pivot
  have hfirst : |(A-B)/s|≤2*δ := by
    rw [abs_div,abs_of_pos hs0]
    exact (div_le_self (abs_nonneg _) hs1).trans hA
  have hsecond : |B*(t-s)/(s*t)|≤(1+2*‖w‖)*δ := by
    rw [abs_div,abs_mul,abs_of_pos (mul_pos hs0 ht0)]
    exact (div_le_self (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hst).trans
      (mul_le_mul hB hD (abs_nonneg _) (by positivity))
  have hbound : |A/s-B/t|≤(3+2*‖w‖)*δ := by
    rw [hsplit]
    linarith [abs_add_le ((A-B)/s) (B*(t-s)/(s*t)),hfirst,hsecond]
  have hsign := (fit_orientation_sign_safe v w pivot seed hs hstable).1
  unfold orientedNormalizedFacet
  by_cases hw : 0<facetResidual w pivot seed
  · rw [if_pos (hsign.2 hw),if_pos hw]
    exact hbound
  · rw [if_neg (fun h ↦ hw (hsign.1 h)),if_neg hw]
    change |- (A/s) - - (B/t)|≤_
    rw [show -(A/s) - -(B/t)= -(A/s-B/t) by ring,abs_neg]
    exact hbound

theorem orientedNormalizedFacet_true_positive_multiple
    (a : (I → ℝ) →ᵃ[ℝ] ℝ) (pivot : I)
    (hp : a.linear (coordinateBasisVector pivot)≠0) (seed : I → ℝ) (hs : 0<a seed) :
    ∃ c>0, ∀ x, orientedNormalizedFacet (trueFacetGraphCoefficients a pivot) pivot seed x=c*a x := by
  let v := trueFacetGraphCoefficients a pivot
  let p := a.linear (coordinateBasisVector pivot)
  let s := graphFacetScale v pivot
  have hs0 : 0 < s := zero_lt_one.trans_le (graphFacetScale_ge_one v pivot)
  have hp0 : p≠0 := hp
  have H (x) : facetResidual v pivot x=a x/p := by
    apply (eq_div_iff hp0).2
    rw [mul_comm]
    exact true_facet_graph_residual a pivot hp x
  refine ⟨1/(|p| * s),by positivity,fun x ↦ ?_⟩
  change orientedNormalizedFacet v pivot seed x=_
  unfold orientedNormalizedFacet
  rw [H seed,H x]
  by_cases h : 0<p
  · rw [if_pos (div_pos hs h),abs_of_pos h]
    change (a x/p)/s=1/(p*s)*a x
    field_simp [hp0,hs0.ne'] <;> ring
  · have hn := lt_of_le_of_ne (le_of_not_gt h) hp0
    rw [if_neg (not_lt_of_ge (div_neg_of_pos_of_neg hs hn).le),abs_of_neg hn]
    change -((a x/p)/s)=1/(-p*s)*a x
    field_simp [hp0,hs0.ne'] <;> ring

#print axioms graphFacetScale_diff
#print axioms orientedNormalizedFacet_error
#print axioms orientedNormalizedFacet_true_positive_multiple

end
end JointPriorBiasPersuasion
