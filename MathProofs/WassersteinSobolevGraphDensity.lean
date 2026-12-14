import MathProofs.WassersteinMollifierL2
import MathProofs.WassersteinWeakDerivativeMollification
import MathProofs.WassersteinScalarNonlocal

/-! Actual weak Sobolev derivatives on the ambient Euclidean space
satisfy the derivative-graph approximation used in the nonlocal EVI
comparison. The Lipschitz-domain extension theorem is separate. -/
open MeasureTheory Set Filter ContinuousLinearMap
open scoped ContDiff Convolution Topology InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean d
local notation "ℒ" => (volume : Measure E)

def globalWeakGradient (f : E → ℝ) (G : E → E) : Prop :=
  ∀ z : E, weakDirectionalDerivative ℒ univ z f (directionGrad G z)

theorem scalarDirectionGraph_of_global_weak
    {f : E → ℝ} {G : E → E} (mf : MemLp f 2 ℒ) (hG : Measurable G)
    (GI : Integrable (fun x ↦ ‖G x‖^2) ℒ) (h : globalWeakGradient f G)
    (z : E) : scalarDirectionGraph f G mf hG GI z := by
  let φ (n : ℕ) : ContDiffBump (0 : E) :=
    let r := (1 : ℝ)/((n : ℝ)+1)
    have rp : 0 < r := by dsimp [r]; positivity
    ⟨r/2,r,half_pos rp,half_lt_self rp⟩
  have Tr : Tendsto (fun n ↦ (φ n).rOut) atTop (𝓝 0) := by
    change Tendsto (fun n : ℕ ↦ (1 : ℝ)/((n : ℝ)+1)) atTop (𝓝 0)
    exact tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_add (tendsto_const_nhds (x:=(1:ℝ))))
  have Ra : ∃ K : ℝ, ∀ᶠ n in atTop, (φ n).rOut ≤ K * (φ n).rIn :=
    ⟨2, Eventually.of_forall fun n ↦ by dsimp [φ]; linarith⟩
  let a (n : ℕ) := mollReal ℒ (φ n) f
  let v := directionGrad G z
  have mv : MemLp v 2 ℒ := directionGrad_memLp hG GI z
  have hloc : LocallyIntegrable f ℒ := mf.locallyIntegrable (by norm_num)
  have hc (n : ℕ) : ContDiff ℝ 1 (a n) :=
    (φ n).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
      (φ n).contDiff_normed hloc
  have eq (n : ℕ) : (fun x ↦ fderiv ℝ (a n) x z) = mollReal ℒ (φ n) v := by
    funext x
    exact weakDirectionalDerivative_mollify z hloc (h z) (φ n) x (subset_univ _)
  let ma (n : ℕ) : MemLp (a n) 2 ℒ := mollReal_memLp (φ n) mf
  let da (n : ℕ) : MemLp (fun x ↦ fderiv ℝ (a n) x z) 2 ℒ :=
    by rw [eq n]; exact mollReal_memLp (φ n) mv
  refine ⟨a,hc,ma,da,mollReal_L2 Tr Ra mf,?_⟩
  apply (mollReal_L2 Tr Ra mv).congr
  intro n
  exact (mollReal_memLp (φ n) mv).toLp_congr (da n)
    (Eventually.of_forall fun x ↦ (congrFun (eq n) x).symm)

theorem lmtv_scalar_nonlocal_limit_of_global_weak
    (hd : 0 < d) {Ω : Set E} (hΩ : IsOpen Ω)
    {f g : E → ℝ} (hf : Measurable f) (hg : Measurable g)
    (mf : MemLp f 2 ℒ) (mg : MemLp g 2 ℒ)
    {G H : E → E} (hG : Measurable G) (hH : Measurable H)
    (GI : Integrable (fun x ↦ ‖G x‖^2) ℒ) (HI : Integrable (fun x ↦ ‖H x‖^2) ℒ)
    (af : globalWeakGradient f G) (ag : globalWeakGradient g H) :
    Tendsto (fun t : ℝ ↦ lmtvScalarApprox Ω t f g)
      (𝓝[>] 0) (𝓝 (∫ x in Ω, inner ℝ (G x) (H x))) :=
  lmtv_scalar_nonlocal_limit hd hΩ hf hg mf mg hG hH GI HI
    (fun z _ ↦ scalarDirectionGraph_of_global_weak mf hG GI af z)
    (fun z _ ↦ scalarDirectionGraph_of_global_weak mg hH HI ag z)

#print axioms scalarDirectionGraph_of_global_weak
#print axioms lmtv_scalar_nonlocal_limit_of_global_weak
end
end WassersteinHarmonicMapUniqueness
