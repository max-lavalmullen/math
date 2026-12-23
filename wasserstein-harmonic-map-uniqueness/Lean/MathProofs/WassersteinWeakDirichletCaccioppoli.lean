import MathProofs.WassersteinLocalizedDQEnergy
import MathProofs.WassersteinWeightedL2Integrals
import MathProofs.WassersteinHarmonicLiftTrace

/-! The boundary Caccioppoli bound follows directly from the exact
zero-Dirichlet graph and does not use any boundary flux limit. -/
open Set Filter MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped Topology ContDiff InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean d
local notation "ℒ" => (volume : Measure E)
local notation "V" => (Lp E 2 ℒ)

set_option maxHeartbeats 1850000 in
theorem weak_dirichlet_boundary_caccioppoli {Ω Q : Set E} (v : zeroDirichletGraph Ω)
    (hQ : MeasurableSet Q)
    (weak : ∀ a : zeroDirichletGraph Ω, (⇑a.val.1) =ᵐ[(ℒ).restrict Q] 0 →
      inner ℝ v.val.2 a.val.2 = 0)
    {χ : E → ℝ} (cs : ContDiff ℝ ∞ χ) (cc : HasCompactSupport χ)
    (avoid : Disjoint (tsupport χ) Q) :
    (∫ x, (χ x)^2*‖v.val.2 x‖^2 ∂ℒ) ≤
      4*(∫ x, (v.val.1 x)^2*‖gradient χ x‖^2 ∂ℒ) := by
  let φ := χ^2
  have ps : ContDiff ℝ ∞ φ := cs.pow 2
  have pc : HasCompactSupport φ := by simpa [φ,pow_two] using (cc.mul_right : HasCompactSupport (fun x => χ x*χ x))
  obtain ⟨M,bM⟩ := pc.exists_bound_of_continuous ps.continuous
  have gp := gradient_contDiff_supported ps pc
  obtain ⟨N,bN⟩ := gp.2.exists_bound_of_continuous gp.1
  let a : zeroDirichletGraph Ω :=
    ⟨dirichletCutoffPair ps bM bN v.val,zeroDirichletGraph_mono inter_subset_left
      (dirichletCutoffPair_mem ps bM bN v)⟩
  have a0 : (⇑a.val.1) =ᵐ[(ℒ).restrict Q] 0 := by
    filter_upwards [ae_mono Measure.restrict_le_self (cutoffPair_scalar_ae ps bM bN v.val),
      ae_restrict_mem hQ] with x hx hxQ
    change a.val.1 x = φ x*v.val.1 x at hx
    have zχ : χ x = 0 := image_eq_zero_of_notMem_tsupport (fun h =>
      disjoint_left.mp avoid h hxQ)
    rw [hx]
    simp [φ,Pi.pow_apply,zχ]
  have w := weak a a0
  rw [L2.inner_def] at w
  let P (x : E) := (χ x)^2*‖v.val.2 x‖^2
  let Q' (x : E) := (v.val.1 x)^2*‖gradient χ x‖^2
  let J (x : E) := inner ℝ (v.val.2 x) (a.val.2 x)
  have JI : Integrable J ℒ := L2.integrable_inner (𝕜:=ℝ) v.val.2 a.val.2
  obtain ⟨M',bM'⟩ := cc.exists_bound_of_continuous cs.continuous
  have gg := gradient_contDiff_supported cs cc
  obtain ⟨N',bN'⟩ := gg.2.exists_bound_of_continuous gg.1
  have IP : Integrable P ℒ := (weighted_sq_integrable_bound (Lp.memLp v.val.2)
    cs.continuous.aestronglyMeasurable ((norm_nonneg _).trans (bM' 0)) (Eventually.of_forall bM')).1
  have IQ : Integrable Q' ℒ := by
    have q := (weighted_sq_integrable_bound (Lp.memLp v.val.1) gg.1.norm.aestronglyMeasurable
      ((norm_nonneg _).trans (bN' 0)) (Eventually.of_forall fun x => by simpa using bN' x)).1
    have eq (x : E) : ‖gradient χ x‖^2*‖v.val.1 x‖^2 = Q' x := by
      rw [Real.norm_eq_abs,sq_abs]; exact mul_comm _ _
    simpa only [eq] using q
  have estimate : ∀ᵐ x ∂ℒ, (1/2:ℝ)*P x ≤ J x+2*Q' x := by
    filter_upwards [cutoffPair_gradient_ae ps bM bN v.val] with x hx
    change a.val.2 x = φ x • v.val.2 x + v.val.1 x • gradient φ x at hx
    have Je : J x = P x+2*χ x*v.val.1 x*inner ℝ (v.val.2 x) (gradient χ x) := by
      change inner ℝ (v.val.2 x) (a.val.2 x) = _
      rw [hx,gradient_sq_cutoff cs,inner_add_right,real_inner_smul_right,real_inner_smul_right,
        real_inner_smul_right,real_inner_self_eq_norm_sq]
      dsimp [P,φ]
      ring
    let A := |χ x| * ‖v.val.2 x‖
    let B := |v.val.1 x| * ‖gradient χ x‖
    have hA : A^2 = P x := by simp [A,P,mul_pow,sq_abs]
    have hB : B^2 = Q' x := by simp [B,Q',mul_pow,sq_abs]
    have ni : |inner ℝ (v.val.2 x) (gradient χ x)| ≤ ‖v.val.2 x‖*‖gradient χ x‖ := by
      rw [← Real.norm_eq_abs]
      exact norm_inner_le_norm (v.val.2 x) (gradient χ x)
    have C : |2*χ x*v.val.1 x*inner ℝ (v.val.2 x) (gradient χ x)| ≤ 2*A*B := by
      simp only [abs_mul,abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))]
      calc
        _ ≤ 2*|χ x| *|v.val.1 x| *(‖v.val.2 x‖*‖gradient χ x‖) :=
          mul_le_mul_of_nonneg_left ni (by positivity)
        _ = _ := by dsimp [A,B]; ring
    have D := neg_le_abs (2*χ x*v.val.1 x*inner ℝ (v.val.2 x) (gradient χ x))
    have Y := sq_nonneg (A-2*B)
    rw [Je,← hA,← hB]
    nlinarith only [C,D,Y]
  have I := integral_mono_ae (IP.const_mul (1/2)) (JI.add (IQ.const_mul 2)) estimate
  change (∫ x, (1/2:ℝ)*P x ∂ℒ) ≤ (∫ x, J x+2*Q' x ∂ℒ) at I
  rw [integral_const_mul,integral_add JI (IQ.const_mul 2),integral_const_mul,
    show (∫ x, J x ∂ℒ) = 0 from w,zero_add] at I
  change (∫ x, P x ∂ℒ) ≤ 4*(∫ x, Q' x ∂ℒ)
  linarith only [I]

#print axioms weak_dirichlet_boundary_caccioppoli
end
end WassersteinHarmonicMapUniqueness
