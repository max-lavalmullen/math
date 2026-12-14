import MathProofs.WassersteinWeakDerivativeL2Algebra
import MathProofs.WassersteinWeakMixedDerivative
import MathProofs.WassersteinWeakNormalRecovery
import MathProofs.WassersteinWeakNormalFlux

/-! The block equations convert the tangential weak L² estimate into
the missing pure normal weak derivative on an open chart half-cap. -/
open Set Filter MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped Topology ContDiff InnerProductSpace ENNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean (d+1)
local notation "ℒ" => (volume : Measure E)
local notation "e" => EuclideanSpace.basisFun (Fin (d+1)) ℝ

theorem euclidean_coordinate_memLp (F : Lp E 2 ℒ) (j : Fin (d+1)) :
    MemLp (fun x => F x j) 2 ℒ := by
  simpa only [EuclideanSpace.basisFun_apply,EuclideanSpace.inner_single_right,
    map_one,one_mul] using (Lp.memLp F).inner_const (𝕜:=ℝ) (e j)

theorem euclidean_gradient_coordinate_inner (v : E) (j : Fin (d+1)) :
    inner ℝ v (e j) = v j := by
  rw [EuclideanSpace.basisFun_apply,EuclideanSpace.inner_single_right]
  simp

set_option maxHeartbeats 2200000 in
theorem graphWeakH2_normal_component {G U : Set E} (v : zeroDirichletGraph G)
    (F : Lp E 2 ℒ) (weak : ∀ t : zeroDirichletGraph U, inner ℝ F t.val.2 = 0)
    (i : Fin (d+1)) (q : Fin d → E → ℝ) (c : E → ℝ)
    (qs : ∀ j, ContDiff ℝ ∞ (q j)) (cs : ContDiff ℝ ∞ c)
    (c1 : ∀ x, 1 ≤ c x) (cv : ∀ x, fderiv ℝ c x (e i) = 0)
    (qv : ∀ j x, fderiv ℝ (q j) x (e i) = 0)
    (qb : ∀ j, ∃ B : ℝ, ∀ x, ‖q j x‖ ≤ B)
    (qD : ∀ j k : Fin d, ∃ B : ℝ, ∀ x, ‖fderiv ℝ (q j) x (e (i.succAbove k))‖ ≤ B)
    (fH : ∀ j, (fun x => F x (i.succAbove j)) =ᵐ[ℒ]
      fun x => v.val.2 x (i.succAbove j) - q j x*v.val.2 x i)
    (fV : (fun x => F x i) =ᵐ[ℒ]
      fun x => c x * v.val.2 x i - ∑ j : Fin d, q j x * v.val.2 x (i.succAbove j))
    (tang : ∀ (k : Fin d) (j : Fin (d+1)), ∃ p : Lp ℝ 2 ℒ,
      weakDirectionalDerivative ℒ U (e (i.succAbove k)) (fun x => v.val.2 x j) (⇑p)) :
    ∀ j : Fin (d+1), ∃ p : Lp ℝ 2 ℒ,
      weakDirectionalDerivative ℒ U (e i) (fun x => v.val.2 x j) (⇑p) := by
  let a (j : Fin d) (x : E) := v.val.2 x (i.succAbove j)
  let b (x : E) := v.val.2 x i
  have ma (j : Fin d) : MemLp (a j) 2 ℒ := euclidean_coordinate_memLp v.val.2 _
  have mb : MemLp b 2 ℒ := euclidean_coordinate_memLp v.val.2 _
  have mx (j : Fin d) : ∃ r : Lp ℝ 2 ℒ, weakDirectionalDerivative ℒ U (e i) (a j) (⇑r) := by
    obtain ⟨r,hr⟩ := tang j i
    have hr' : weakDirectionalDerivative ℒ U (e (i.succAbove j))
        (fun x => inner ℝ (v.val.2 x) (e i)) (⇑r) := by
      simpa only [euclidean_gradient_coordinate_inner] using hr
    exact ⟨r,by simpa only [a,euclidean_gradient_coordinate_inner] using
      weak_mixed_derivative_of_dirichlet v (e (i.succAbove j)) (e i) hr'⟩
  have fx (j : Fin d) : ∃ r : Lp ℝ 2 ℒ,
      weakDirectionalDerivative ℒ U (e (i.succAbove j)) (fun x => F x (i.succAbove j)) (⇑r) := by
    obtain ⟨ua,ha⟩ := tang j (i.succAbove j)
    obtain ⟨ub,hb⟩ := tang j i
    obtain ⟨B,hB⟩ := qb j
    obtain ⟨N,hN⟩ := qD j j
    obtain ⟨pc,pg,ph⟩ := weakDerivative_bounded_multiplier (qs j) hB hN mb (Lp.memLp ub) hb
    have W := weakDerivative_memLp_add (ma j) pc.neg (Lp.memLp ua) pg.neg ha (weakDerivative_neg ph)
    let f := (fun x => ua x) + -(fun x => q j x * ub x + fderiv ℝ (q j) x (e (i.succAbove j))*b x)
    have mf : MemLp f 2 ℒ := (Lp.memLp ua).add pg.neg
    refine ⟨mf.toLp f,?_⟩
    refine weakDerivative_congr_ambient_ae ?_ mf.coeFn_toLp.symm W
    simpa only [Pi.add_apply,Pi.neg_apply,← sub_eq_add_neg] using (fH j).symm
  choose Q hQ using fx
  have nv := weak_normal_flux_of_tangential F weak i (q := Q) hQ
  choose J hJ using mx
  let f (j : Fin d) (x : E) := q j x * a j x
  let h (j : Fin d) (x : E) := q j x * J j x + fderiv ℝ (q j) x (e i)*a j x
  have product (j : Fin d) :
      MemLp (f j) 2 ℒ ∧ MemLp (h j) 2 ℒ ∧ weakDirectionalDerivative ℒ U (e i) (f j) (h j) := by
    obtain ⟨B,hB⟩ := qb j
    exact weakDerivative_bounded_multiplier (qs j) hB
      (fun x => by rw [qv j x,norm_zero]) (ma j) (Lp.memLp (J j)) (hJ j)
  obtain ⟨us,uv,uh⟩ := weakDerivative_memLp_finset_sum (μ := ℒ) (U := U) (z := e i)
    (Finset.univ : Finset (Fin d)) (f := f) (p := h)
    (fun j _ => (product j).1) (fun j _ => (product j).2.1) (fun j _ => (product j).2.2)
  have mm : MemLp (∑ j : Fin d, ⇑(Q j)) 2 ℒ := by
    rw [show (∑ j : Fin d, ⇑(Q j) : E → ℝ) = (fun x => ∑ j : Fin d, Q j x)
      from funext (by intro x; simp only [Finset.sum_apply])]
    exact memLp_finset_sum (Finset.univ : Finset (Fin d)) (fun j _ => Lp.memLp (Q j))
  let W : E → ℝ := (fun x => F x i) + ∑ j : Fin d, f j
  let L : E → ℝ := -(∑ j : Fin d, ⇑(Q j)) + ∑ j : Fin d, h j
  have mW : MemLp W 2 ℒ := (euclidean_coordinate_memLp F i).add us
  have mL : MemLp L 2 ℒ := mm.neg.add uv
  have nW : weakDirectionalDerivative ℒ U (e i) W L := by
    have n' : weakDirectionalDerivative ℒ U (e i) (fun x => F x i) (-(∑ j : Fin d, ⇑(Q j))) := by
      rw [show (-(∑ j : Fin d, ⇑(Q j)) : E → ℝ) = (fun x => -(∑ j : Fin d, Q j x))
        from funext (by intro x; simp only [Pi.neg_apply,Finset.sum_apply])]
      exact nv
    exact weakDerivative_memLp_add (euclidean_coordinate_memLp F i) us mm.neg uv n' uh
  have eW : W =ᵐ[ℒ] (fun x => c x*b x) := by
    filter_upwards [fV] with x hx
    simp only [W,Pi.add_apply,Finset.sum_apply,f,a,b,hx,sub_add_cancel]
  obtain ⟨mD,wD⟩ := weakNormalDerivative_divide_nonvanishing (e i) mW mL nW cs c1 cv eW
  intro j
  by_cases hj : j = i
  · subst j
    refine ⟨mD.toLp _,?_⟩
    exact weakDerivative_congr_ambient_ae (EventuallyEq.rfl) mD.coeFn_toLp.symm wD
  · obtain ⟨k,hk⟩ := Fin.exists_succAbove_eq hj
    rw [← hk]
    exact ⟨J k,hJ k⟩

#print axioms graphWeakH2_normal_component
end
end WassersteinHarmonicMapUniqueness
