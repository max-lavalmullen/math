import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! The actual dimensional constant in LMTV (2.1): an isotropic
Lebesgue integral, not a free normalization factor. -/
open MeasureTheory Set
open scoped InnerProductSpace Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}

abbrev SourceEuclidean (d : ℕ) := EuclideanSpace ℝ (Fin d)

def sourceBall (d : ℕ) : Set (SourceEuclidean d) := Metric.closedBall 0 1

def lmtvCd (d : ℕ) : ℝ :=
  (∫ z in sourceBall d, ‖z‖^2) / (d : ℝ)

theorem iso_preserves_ball_integral (T : SourceEuclidean d ≃ₗᵢ[ℝ] SourceEuclidean d)
    (a : SourceEuclidean d → ℝ) :
    (∫ z in sourceBall d, a (T z)) = ∫ z in sourceBall d, a z := by
  have hpre : T ⁻¹' sourceBall d = sourceBall d := by
    ext z
    simp [sourceBall, Metric.mem_closedBall, dist_zero_right, T.norm_map]
  have hp := T.measurePreserving.restrict_preimage (s := sourceBall d) Metric.isClosed_closedBall.measurableSet
  rw [hpre] at hp
  exact hp.integral_comp T.toHomeomorph.measurableEmbedding a

def coordMoment (i j : Fin d) : ℝ :=
  ∫ z : SourceEuclidean d in sourceBall d, z i * z j

theorem coordMoment_offdiag (i j : Fin d) (h : i ≠ j) : coordMoment i j = 0 := by
  classical
  let T := LinearIsometryEquiv.piLpCongrRight 2
    (fun k : Fin d ↦ if k = i then (LinearIsometryEquiv.neg ℝ : ℝ ≃ₗᵢ[ℝ] ℝ) else .refl ℝ ℝ)
  have applyT (x : SourceEuclidean d) (k : Fin d) : T x k = if k = i then -x k else x k := by
    by_cases hk : k = i
    · subst k; simp [T, LinearIsometryEquiv.piLpCongrRight_apply]
    · simp [T, LinearIsometryEquiv.piLpCongrRight_apply, hk]
  have he := iso_preserves_ball_integral T (fun z ↦ z i*z j)
  change (∫ z in sourceBall d, T z i * T z j) = coordMoment i j at he
  simp only [applyT, if_true, eq_self_iff_true, if_neg h.symm, neg_mul, integral_neg] at he
  change -coordMoment i j = coordMoment i j at he
  linarith

theorem coordMoment_diag_eq (i j : Fin d) : coordMoment i i = coordMoment j j := by
  classical
  let T : SourceEuclidean d ≃ₗᵢ[ℝ] SourceEuclidean d :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i j)
  have app (x : SourceEuclidean d) : T x i = x j := by
    simpa [T, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'] using
      congrArg (fun k : Fin d ↦ x k) (Equiv.swap_apply_left i j)
  have he := iso_preserves_ball_integral T (fun z ↦ z i*z i)
  change (∫ z in sourceBall d, T z i * T z i) = coordMoment i i at he
  simp only [app] at he
  exact he.symm

theorem sourceBall_compact (d : ℕ) : IsCompact (sourceBall d) :=
  isCompact_closedBall _ _

theorem lmtvCd_pos (hd : 0 < d) : 0 < lmtvCd d := by
  let P := fun z : SourceEuclidean d ↦ ‖z‖ ^ 2
  let U : Set (SourceEuclidean d) := {z | 0 < ‖z‖ ∧ ‖z‖ < 1}
  have hU : IsOpen U := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hNU : U.Nonempty := by
    refine ⟨EuclideanSpace.single ⟨0,hd⟩ (1/2 : ℝ), ?_⟩
    change 0 < ‖EuclideanSpace.single _ (1/2 : ℝ)‖ ∧ ‖EuclideanSpace.single _ (1/2 : ℝ)‖ < 1
    norm_num [EuclideanSpace.norm_single]
  have hP : Continuous P := continuous_norm.pow 2
  have Q : 0 < ∫ z in sourceBall d, P z := by
    apply (integral_pos_iff_support_of_nonneg (fun z ↦ sq_nonneg ‖z‖)
      (hP.continuousOn.integrableOn_compact (sourceBall_compact d))).2
    rw [Measure.restrict_apply hP.isOpen_support.measurableSet]
    refine (hU.measure_pos volume hNU).trans_le (measure_mono ?_)
    intro z hz
    change 0 < ‖z‖ ∧ ‖z‖ < 1 at hz
    refine ⟨?_, ?_⟩
    · exact (sq_pos_of_pos hz.1).ne'
    · simpa [sourceBall, Metric.mem_closedBall] using hz.2.le
  exact div_pos Q (by exact_mod_cast hd)

theorem continuous_source_coord (i : Fin d) : Continuous (fun z : SourceEuclidean d ↦ z i) :=
  (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin d ↦ ℝ) i).continuous

theorem coordMoment_diag (i : Fin d) : coordMoment i i = lmtvCd d := by
  have hd : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt))
  have hi (j : Fin d) : IntegrableOn (fun z : SourceEuclidean d ↦ z j * z j)
      (sourceBall d) := ((continuous_source_coord j).mul (continuous_source_coord j )).continuousOn.integrableOn_compact
        (sourceBall_compact d)
  have hs : (∫ z in sourceBall d, ‖z‖^2) = ∑ j : Fin d, coordMoment j j := by
    simp_rw [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, pow_two]
    exact integral_finset_sum _ (fun j _ ↦ hi j)
  rw [lmtvCd, hs, eq_div_iff hd, Finset.sum_congr rfl (fun j _ ↦ coordMoment_diag_eq j i),
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

theorem unitBall_direction_pairing (u v : SourceEuclidean d) :
    (∫ z in sourceBall d, inner ℝ u z * inner ℝ v z) =
      lmtvCd d * inner ℝ u v := by
  classical
  let I : Finset (Fin d) := Finset.univ
  have dot (a b : SourceEuclidean d) : inner ℝ a b = ∑ i ∈ I, a i * b i := by
    simp [I, PiLp.inner_apply, RCLike.inner_apply, mul_comm]
  have hI (i j : Fin d) : IntegrableOn (fun z : SourceEuclidean d ↦
      (u i * v j) * (z i * z j)) (sourceBall d) :=
    (continuous_const.mul ((continuous_source_coord i).mul (continuous_source_coord j)))
      |>.continuousOn.integrableOn_compact (sourceBall_compact d)
  have ex (z : SourceEuclidean d) : inner ℝ u z * inner ℝ v z =
      ∑ i ∈ I, ∑ j ∈ I, (u i*v j) * (z i*z j) := by
    rw [dot u z, dot v z, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [ex]
  rw [integral_finset_sum _ (fun i _ ↦ integrable_finset_sum _ (fun j _ ↦ hI i j))]
  have row (i : Fin d) : (∫ z : SourceEuclidean d in sourceBall d,
        ∑ j ∈ I, (u i*v j) * (z i*z j)) = (u i*v i) * lmtvCd d := by
    rw [integral_finset_sum _ (fun j _ ↦ hI i j)]
    simp only [integral_const_mul]
    change (∑ j ∈ I, (u i*v j) * coordMoment i j) = _
    rw [Finset.sum_eq_single i]
    · rw [coordMoment_diag i]
    · intro j _ hj
      rw [coordMoment_offdiag i j hj.symm, mul_zero]
    · simp [I]
  simp_rw [row, dot, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

#print axioms lmtvCd_pos
#print axioms coordMoment_offdiag
#print axioms coordMoment_diag
#print axioms unitBall_direction_pairing
end
end WassersteinHarmonicMapUniqueness
