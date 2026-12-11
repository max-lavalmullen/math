import MathProofs.PersuasionTightenedChartCandidate
import MathProofs.PersuasionActualFacetRate

/-! A strict seed and uniform actual learned row error imply that the
inward-shifted rational chart body contains a controlled homothety of the
true weak cell, passes the computable seed test, and consists entirely
of strict winners, including in comparisons omitted from the template. -/
namespace JointPriorBiasPersuasion
open Set Filter Matrix
open scoped Topology
noncomputable section
variable {d m : ℕ}

def rationalRowSlack (r : RationalRow d) (x : Fin d → ℝ) : ℝ :=
  (r.2:ℝ)-∑ i,(r.1 i:ℝ)*x i

theorem rationalRowSlack_eq (v : Fin m → RationalRow d) (j : Fin m) (x : Fin d → ℝ) :
    rationalRowSlack (v j) x =
      (v j).2-rationalRowsReal (Matrix.of (fun i ↦ (v i).1)) j x := by
  simp [rationalRowSlack,rationalRowsReal_eq,Matrix.mulVec,dotProduct]

theorem chartCandidate_slack_iff (v : Fin m → RationalRow d) (δ : ℚ) (x : Fin d → ℝ) :
    x∈tightenedChartCandidate v δ ↔ x∈coordinateSimplex d ∧
      (∀ i, (δ:ℝ)≤x i) ∧ (δ:ℝ)≤1-∑ i,x i ∧ ∀ j, (δ:ℝ)≤rationalRowSlack (v j) x := by
  rw [tightenedChartCandidate_iff]
  simp only [rationalRowSlack_eq]
  constructor
  · rintro ⟨hD,hx,hs,hv⟩
    exact ⟨hD,hx,by linarith,fun j ↦ by linarith [hv j]⟩
  · rintro ⟨hD,hx,hs,hv⟩
    exact ⟨hD,hx,by linarith,fun j ↦ by linarith [hv j]⟩

theorem chartCandidate_strict_seed_iff (v : Fin m → RationalRow d) (δ : ℚ) (q : Fin d → ℚ) :
    candidateSeedPasses v δ q ↔ rationalOpenChart q ∧ (∀ i, (δ:ℝ)<ratVector q i) ∧
      (δ:ℝ)<1-∑ i,ratVector q i ∧ ∀ j, (δ:ℝ)<rationalRowSlack (v j) (ratVector q) := by
  unfold candidateSeedPasses
  rw [cast_rationalRows_strict]
  apply and_congr_right
  intro _
  simp only [rationalRowSlack_eq]
  constructor
  · intro h
    refine ⟨fun i ↦ ?_,?_,fun j ↦ ?_⟩
    · have H := h (.inl (.inl i))
      simp only [candidateMatrix,candidateTarget,chartRows_value_coordinate,chartTargets,Rat.cast_sub,
        Rat.cast_zero] at H
      linarith
    · have H := h (.inl (.inr ()))
      simp only [candidateMatrix,candidateTarget,chartRows_value_sum,chartTargets,Rat.cast_sub,Rat.cast_one] at H
      linarith
    · have H := h (.inr j)
      simp only [candidateMatrix,candidateTarget,chartRows_value_extra,chartTargets,Rat.cast_sub] at H
      linarith
  · rintro ⟨hx,hsm,ha⟩ ((i|j)|k)
    · simp only [candidateMatrix,candidateTarget,chartRows_value_coordinate,chartTargets,Rat.cast_sub,
        Rat.cast_zero]
      linarith [hx i]
    · cases j
      simp only [candidateMatrix,candidateTarget,chartRows_value_sum,chartTargets,Rat.cast_sub,Rat.cast_one]
      linarith
    · simp only [candidateMatrix,candidateTarget,chartRows_value_extra,chartTargets,Rat.cast_sub]
      linarith [ha k]

theorem exists_uniform_positive_floor {I : Type*} [Fintype I] (f : I → ℝ)
    (h : ∀ i, 0<f i) : ∃ c>0, ∀ i, c≤f i := by
  classical
  let S : Finset ℝ := insert 1 (Finset.univ.image f)
  have hS : S.Nonempty := ⟨1,Finset.mem_insert_self ..⟩
  refine ⟨S.min' hS,?_,fun i ↦ Finset.min'_le _ _ ?_⟩
  · have hh := Finset.min'_mem S hS
    rcases Finset.mem_insert.mp hh with h1|hh
    · rw [h1]; norm_num
    · obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hh
      rw [← hi]; exact h i
  · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem f (Finset.mem_univ i))

theorem eventual_chartCandidate_sandwich {J : Type*} [Fintype J] [DecidableEq J]
    (f : J → (Fin d → ℝ) →ᵃ[ℝ] ℝ) (retained : Finset J) (index : Fin m → J)
    (hret : ∀ j, j∈retained ↔ ∃ i, index i=j)
    (hrepr : keepAffineComparisons (coordinateSimplex d) f retained =
      keepAffineComparisons (coordinateSimplex d) f Finset.univ)
    (scale : Fin m → ℝ) (hscale : ∀ i, 0<scale i) (p : Fin d → ℚ)
    (hp : rationalOpenChart p) (hseed : ∀ j,0<f j (ratVector p))
    (learned : ℕ → Fin m → RationalRow d) (C : ℝ) (hC : 0≤C)
    (herr : ∀ᶠ T : ℕ in atTop, ∀ x∈coordinateSimplex d,∀ i,
      |rationalRowSlack (learned T i) x-scale i*f (index i) x|≤C*horizonRatio T^(d+3)) :
    ∃ K>0, ∀ᶠ T : ℕ in atTop,
      let θ := K*horizonRatio T^(d+2)
      let Q := tightenedChartCandidate (learned T) (rationalInset d T)
      let P := keepAffineComparisons (coordinateSimplex d) f Finset.univ
      θ∈Ioo (0:ℝ) 1 ∧ candidateSeedPasses (learned T) (rationalInset d T) p ∧
        contractToward P (ratVector p) θ ⊆ Q ∧ Q⊆P ∧
        ∀ x∈Q, ∀ j, 0<f j x := by
  let q := ratVector p
  have hq := (rationalOpenChart_iff p).mp hp
  have hqD := openChart_subset_closed d hq
  have hqC : q∈keepAffineComparisons (coordinateSimplex d) f Finset.univ :=
    ⟨hqD,fun j _ ↦ (hseed j).le⟩
  let margins : (Fin d ⊕ Unit) ⊕ Fin m → ℝ
    | .inl (.inl i) => q i
    | .inl (.inr _) => 1-∑ i,q i
    | .inr i => scale i*f (index i) q
  have hm : ∀ i,0<margins i := by
    rintro ((i|j)|k)
    · exact hq.1 i
    · exact sub_pos.mpr hq.2
    · exact mul_pos (hscale k) (hseed _)
  obtain ⟨ρ,hρ,hbound⟩ := exists_uniform_positive_floor margins hm
  have hcoord (i : Fin d) : ρ≤q i := hbound (.inl (.inl i))
  have hsum : ρ≤1-∑ i,q i := hbound (.inl (.inr ()))
  have hlearn (i : Fin m) : ρ≤scale i*f (index i) q := hbound (.inr i)
  let K := (2+C)/ρ
  have hK : 0<K := by dsimp [K]; positivity
  refine ⟨K,hK,?_⟩
  filter_upwards [herr,eventually_cast_horizon_gt C,eventually_horizonPow_lt (d+1) K⁻¹ (by positivity)]
    with T hE hCt ht
  let θ := K*horizonRatio T^(d+2)
  let δ := horizonRatio T^(d+2)
  let ε := horizonRatio T^(d+3)
  have hδ : 0<δ := pow_pos (horizonRatio_positive T) _
  have hδε : ε≤δ := horizonRatio_pow_succ_le T (d+2)
  have hsmall : C*ε<δ := fit_error_below_inset T d C hCt
  have hθ : θ∈Ioo (0:ℝ) 1 := by
    refine ⟨mul_pos hK hδ,?_⟩
    simpa [θ,mul_comm] using (mul_lt_mul_of_pos_right ht hK).trans_le
      (by simp [hK.ne'] : K⁻¹*K≤1)
  have hmargin : θ*ρ=(2+C)*δ := by
    dsimp [θ,K,δ]
    field_simp [hρ.ne']
  have hslack : δ+C*ε < θ*ρ := by
    rw [hmargin]
    nlinarith [mul_le_mul_of_nonneg_left hδε hC]
  have hslackρ : δ+C*ε<ρ := hslack.trans
    (by simpa using mul_lt_mul_of_pos_right hθ.2 hρ)
  have hcast : (rationalInset d T:ℝ)=δ := by simp [rationalInset,δ]
  refine ⟨hθ,?_,?_,?_,?_⟩
  · apply (chartCandidate_strict_seed_iff _ _ _).2
    simp only [hcast]
    refine ⟨hp,fun i ↦ ?_,?_,fun i ↦ ?_⟩
    · linarith [hcoord i,mul_nonneg hC (pow_nonneg (horizonRatio_positive T).le (d+3))]
    · linarith [hsum,mul_nonneg hC (pow_nonneg (horizonRatio_positive T).le (d+3))]
    · have hh := (abs_le.mp (hE q hqD i)).1
      linarith [hlearn i]
  · rintro _ ⟨x,hx,rfl⟩
    let y := (1-θ) • x+θ • q
    have hyD : y∈coordinateSimplex d :=
      coordinateSimplex_convex d hx.1 hqD (sub_nonneg.mpr hθ.2.le) hθ.1.le (by ring)
    apply (chartCandidate_slack_iff _ _ _).2
    simp only [hcast]
    refine ⟨hyD,fun i ↦ ?_,?_,fun i ↦ ?_⟩
    · change δ≤(1-θ)*x i+θ*q i
      have hA := mul_nonneg (sub_nonneg.mpr hθ.2.le) (hx.1.1 i)
      have hB := mul_le_mul_of_nonneg_left (hcoord i) hθ.1.le
      linarith [mul_nonneg hC (pow_nonneg (horizonRatio_positive T).le (d+3))]
    · have he : (∑ i,y i)=(1-θ)*(∑ i,x i)+θ*(∑ i,q i) := by
        change (∑ i,((1-θ)*x i+θ*q i))=_
        simp [Finset.sum_add_distrib,Finset.mul_sum]
      rw [he]
      have hA := mul_le_mul_of_nonneg_left hx.1.2 (sub_nonneg.mpr hθ.2.le)
      have hB := mul_le_mul_of_nonneg_left hsum hθ.1.le
      linarith [mul_nonneg hC (pow_nonneg (horizonRatio_positive T).le (d+3))]
    · have hA := mul_nonneg (sub_nonneg.mpr hθ.2.le)
          (mul_nonneg (hscale i).le (hx.2 (index i) (Finset.mem_univ _)))
      have hB := mul_le_mul_of_nonneg_left (hlearn i) hθ.1.le
      have hErr := (abs_le.mp (hE y hyD i)).1
      have he : f (index i) y=(1-θ)*f (index i) x+θ*f (index i) q :=
        affine_interpolation ..
      rw [he] at hErr
      linarith only [hErr,hA,hB,hslack,show scale i*((1-θ)*f (index i) x+θ*f (index i) q)=
        (1-θ)*(scale i*f (index i) x)+θ*(scale i*f (index i) q) by ring]
  · intro x hx
    obtain ⟨hD,_,_,hL⟩ := (chartCandidate_slack_iff _ _ _).1 hx
    rw [← hrepr]
    refine ⟨hD,fun j hj ↦ ?_⟩
    obtain ⟨i,rfl⟩ := (hret j).1 hj
    have H := (abs_le.mp (hE x hD i)).2
    rw [hcast] at hL
    by_contra! hbad
    linarith [mul_neg_of_pos_of_neg (hscale i) hbad,hL i]
  · intro x hx
    obtain ⟨hD,hcoord',hsum',hL⟩ := (chartCandidate_slack_iff _ _ _).1 hx
    simp only [hcast] at hcoord' hsum' hL
    apply strict_retained_rows_imply_all_strict retained f hrepr q x hseed
    · exact ⟨fun i ↦ hδ.trans_le (hcoord' i),by linarith⟩
    · intro j hj
      obtain ⟨i,rfl⟩ := (hret j).1 hj
      have H := (abs_le.mp (hE x hD i)).2
      by_contra! hbad
      have hneg := mul_nonpos_of_nonneg_of_nonpos (hscale i).le hbad
      linarith [hL i]

#print axioms exists_uniform_positive_floor
#print axioms eventual_chartCandidate_sandwich
end
end JointPriorBiasPersuasion
