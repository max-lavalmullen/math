import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Convex.Function

/-! The bounded Rockafellar path potential, with strict monotonicity
on the differentiability fibers of both the forward and reverse graphs. -/
open MeasureTheory MeasureTheory.Measure Set Filter
open scoped ENNReal NNReal InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def cyclicPathScore (p : E × E) : List (E × E) → E → ℝ
  | [], z => ⟪z-p.1,p.2⟫_ℝ
  | q :: L, z => ⟪q.1-p.1,p.2⟫_ℝ + cyclicPathScore q L z

def CyclicMonotoneCouplingSet (G : Set (E × E)) : Prop :=
  ∀ p ∈ G, ∀ L : List (E × E), (∀ q ∈ L, q ∈ G) → cyclicPathScore p L p.1 ≤ 0

def CouplingSupports (φ : E → ℝ) (x y : E) : Prop :=
  ∀ z, φ x + ⟪z-x,y⟫_ℝ ≤ φ z

theorem cyclicPathScore_append (p q : E × E) (L : List (E × E)) (z : E) :
    cyclicPathScore p (L ++ [q]) z = cyclicPathScore p L q.1 + ⟪z-q.1,q.2⟫_ℝ := by
  induction L generalizing p with
  | nil => rfl
  | cons a L ih => simp only [List.cons_append,cyclicPathScore,ih,add_assoc]

theorem cyclicPathScore_affine (p : E × E) (L : List (E × E)) :
    ∃ q, (q = p ∨ q ∈ L) ∧
      ∀ z w, cyclicPathScore p L z = cyclicPathScore p L w + ⟪z-w,q.2⟫_ℝ := by
  induction L generalizing p with
  | nil =>
    refine ⟨p,Or.inl rfl,fun z w ↦ ?_⟩
    simp only [cyclicPathScore,inner_sub_left]
    ring
  | cons a L ih =>
    obtain ⟨q,hq,H⟩ := ih a
    have hh : q ∈ a :: L := by
      rcases hq with rfl | hq
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ hq
    exact ⟨q,Or.inr hh,fun z w ↦ by simp only [cyclicPathScore,H z w,add_assoc]⟩

theorem cyclic_support_potential {G : Set (E × E)} (cyc : CyclicMonotoneCouplingSet G)
    (hG : G.Nonempty) (C : ℝ≥0) (bound : ∀ p ∈ G, ‖p.2‖ ≤ C) :
    ∃ φ : E → ℝ, LipschitzWith C φ ∧ ConvexOn ℝ univ φ ∧
      ∀ p ∈ G, CouplingSupports φ p.1 p.2 := by
  obtain ⟨p,hp⟩ := hG
  let P := {L : List (E × E) | ∀ q ∈ L, q ∈ G}
  let A (z : E) := (fun L ↦ cyclicPathScore p L z) '' P
  let φ (z : E) := sSup (A z)
  have na (z : E) : (A z).Nonempty :=
    ⟨_,⟨[], by simp [P], rfl⟩⟩
  have mem (L : List (E × E)) (hL : L ∈ P) (z : E) :
      cyclicPathScore p L z ∈ A z := mem_image_of_mem _ hL
  have slope (L : List (E × E)) (hL : L ∈ P) :
      ∃ q ∈ G, ∀ z w, cyclicPathScore p L z =
        cyclicPathScore p L w + ⟪z-w,q.2⟫_ℝ := by
    obtain ⟨q,hq,H⟩ := cyclicPathScore_affine p L
    exact ⟨q,hq.elim (fun e ↦ e.symm ▸ hp) (hL q),H⟩
  have step (L : List (E × E)) (hL : L ∈ P) (z w : E) :
      cyclicPathScore p L z ≤ cyclicPathScore p L w + (C:ℝ)*‖z-w‖ := by
    obtain ⟨q,hq,H⟩ := slope L hL
    rw [H z w]
    apply add_le_add_left
    exact (real_inner_le_norm _ _).trans
      (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (bound q hq) (norm_nonneg _))
  have ba (z : E) : BddAbove (A z) := by
    refine ⟨(C:ℝ)*‖z-p.1‖,?_⟩
    rintro _ ⟨L,hL,rfl⟩
    exact (step L hL _ _).trans (by linarith [cyc p hp L hL])
  have boundφ (z w : E) : φ z ≤ φ w+(C:ℝ)*‖z-w‖ := by
    apply csSup_le (na z)
    rintro _ ⟨L,hL,rfl⟩
    exact (step L hL z w).trans (add_le_add_right (le_csSup (ba w) (mem L hL w)) _)
  refine ⟨φ,lipschitzWith_iff_dist_le_mul.mpr ?_,⟨convex_univ,?_⟩,?_⟩
  · intro z w
    rw [Real.dist_eq,dist_eq_norm,abs_le]
    have H := boundφ w z
    rw [norm_sub_rev] at H
    exact ⟨by linarith,by linarith [boundφ z w]⟩
  · intro z _ w _ a b ha hb hab
    change φ (a • z+b • w) ≤ a*φ z+b*φ w
    apply csSup_le (na _)
    rintro _ ⟨L,hL,rfl⟩
    obtain ⟨q,_,H⟩ := slope L hL
    have mix : cyclicPathScore p L (a • z+b • w) =
        a*cyclicPathScore p L z+b*cyclicPathScore p L w := by
      rw [H (a•z+b•w) 0,H z 0,H w 0]
      simp only [sub_zero,inner_add_left,real_inner_smul_left]
      linear_combination cyclicPathScore p L 0 * (-hab)
    change cyclicPathScore p L (a • z+b • w) ≤ _
    rw [mix]
    exact add_le_add (mul_le_mul_of_nonneg_left (le_csSup (ba z) (mem L hL z)) ha)
      (mul_le_mul_of_nonneg_left (le_csSup (ba w) (mem L hL w)) hb)
  · intro q hq z
    have U (L : List (E × E)) (hL : L ∈ P) : L ++ [q] ∈ P := by
      intro x hx
      simp only [List.mem_append,List.mem_singleton] at hx
      exact hx.elim (hL x) (fun e ↦ e.symm ▸ hq)
    have V : φ q.1 ≤ φ z - ⟪z-q.1,q.2⟫_ℝ := by
      apply csSup_le (na _)
      rintro _ ⟨L,hL,rfl⟩
      have R := le_csSup (ba z) (mem _ (U L hL) z)
      rw [cyclicPathScore_append] at R
      linarith
    linarith

/-- Restricting the Legendre transform to first coordinates of the support
makes it everywhere finite without changing its supporting faces on the graph. -/
theorem cyclic_support_dual_potential {G : Set (E × E)} {φ : E → ℝ}
    (hG : G.Nonempty) (C : ℝ≥0) (bound : ∀ p ∈ G, ‖p.1‖ ≤ C)
    (S : ∀ p ∈ G, CouplingSupports φ p.1 p.2) :
    ∃ ψ : E → ℝ, LipschitzWith C ψ ∧ ∀ p ∈ G, CouplingSupports ψ p.2 p.1 := by
  obtain ⟨p,hp⟩ := hG
  let g (z : E) (q : E × E) := ⟪z,q.1⟫_ℝ-φ q.1
  let A (z : E) := g z '' G
  let ψ (z : E) := sSup (A z)
  have na (z : E) : (A z).Nonempty := ⟨_,mem_image_of_mem _ hp⟩
  have step (z w : E) (q : E × E) (hq : q ∈ G) :
      g z q ≤ g w q+(C:ℝ)*‖z-w‖ := by
    have T := (real_inner_le_norm (z-w) q.1).trans
      (show ‖z-w‖*‖q.1‖ ≤ (C:ℝ)*‖z-w‖ by
        rw [mul_comm (C:ℝ)]; exact mul_le_mul_of_nonneg_left (bound q hq) (norm_nonneg _))
    simp only [inner_sub_left] at T
    dsimp [g]
    linarith
  have peak (p : E × E) (hp : p ∈ G) (q : E × E) : g p.2 q ≤ g p.2 p := by
    have H := S p hp q.1
    rw [inner_sub_left,real_inner_comm p.2 q.1,real_inner_comm p.2 p.1] at H
    dsimp [g]
    linarith
  have ub (z : E) : BddAbove (A z) := by
    refine ⟨g p.2 p+(C:ℝ)*‖z-p.2‖,?_⟩
    rintro _ ⟨q,hq,rfl⟩
    exact (step z p.2 q hq).trans (add_le_add_right (peak p hp q) _)
  have L (z w : E) : ψ z ≤ ψ w+(C:ℝ)*‖z-w‖ := by
    apply csSup_le (na z)
    rintro _ ⟨q,hq,rfl⟩
    exact (step z w q hq).trans (add_le_add_right (le_csSup (ub w) (mem_image_of_mem _ hq)) _)
  refine ⟨ψ,lipschitzWith_iff_dist_le_mul.mpr ?_,?_⟩
  · intro z w
    rw [Real.dist_eq,dist_eq_norm,abs_le]
    have H := L w z
    rw [norm_sub_rev] at H
    exact ⟨by linarith,by linarith [L z w]⟩
  · intro q hq z
    have eq : ψ q.2 = g q.2 q := le_antisymm
      (csSup_le (na _) (by rintro _ ⟨y,_,rfl⟩; exact peak q hq y))
      (le_csSup (ub _) (mem_image_of_mem _ hq))
    have h : g z q ≤ ψ z := le_csSup (ub _) (mem_image_of_mem _ hq)
    rw [eq,inner_sub_left]
    dsimp only [g] at h ⊢
    linarith

theorem couplingSupports_fderiv {φ : E → ℝ} {x a : E}
    (hφ : DifferentiableAt ℝ φ x) (ha : CouplingSupports φ x a) :
    fderiv ℝ φ x = innerSL ℝ a := by
  let g (t : E) := φ t - (innerSL ℝ a) (t-x)
  have min : IsLocalMin g x := Filter.Eventually.of_forall (fun t ↦ by
    change φ x - (innerSL ℝ a) (x-x) ≤ φ t - (innerSL ℝ a) (t-x)
    rw [_root_.sub_self x,map_zero,sub_zero,le_sub_iff_add_le,innerSL_apply,real_inner_comm]
    exact ha t)
  have dg : HasFDerivAt g (fderiv ℝ φ x-innerSL ℝ a) x := by
    apply hφ.hasFDerivAt.sub
    simpa only [ContinuousLinearMap.comp_id] using
      (innerSL ℝ a).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x)
  exact sub_eq_zero.mp (min.hasFDerivAt_eq_zero dg)

theorem couplingSupports_unique {φ : E → ℝ} {x y z : E}
    (hφ : DifferentiableAt ℝ φ x) (hy : CouplingSupports φ x y) (hz : CouplingSupports φ x z) :
    y = z := by
  have H := DFunLike.congr_fun ((couplingSupports_fderiv hφ hy).symm.trans
    (couplingSupports_fderiv hφ hz)) (y-z)
  simp only [innerSL_apply] at H
  have J : ‖y-z‖^2 = 0 := by
    rw [← real_inner_self_eq_norm_sq,inner_sub_left,H,_root_.sub_self]
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (y-z)]))

theorem couplingSupports_strict {φ ψ : E → ℝ} {x y u v : E}
    (dx : DifferentiableAt ℝ φ x) (dy : DifferentiableAt ℝ ψ y)
    (p : CouplingSupports φ x y) (q : CouplingSupports φ u v)
    (r : CouplingSupports ψ y x) (s : CouplingSupports ψ v u)
    (hne : x ≠ u) : 0 < ⟪x-u,y-v⟫_ℝ := by
  have xy := p u
  have uv := q x
  rw [inner_sub_right]
  have neg : ⟪u-x,y⟫_ℝ = -⟪x-u,y⟫_ℝ := by simp only [inner_sub_left]; ring
  by_contra! h
  have eq : φ u + ⟪x-u,v⟫_ℝ = φ x := by linarith
  have q' : CouplingSupports φ x v := by
    intro z
    have Q := q z
    simp only [inner_sub_left] at eq Q ⊢
    linarith
  have yv := couplingSupports_unique dx p q'
  exact hne (couplingSupports_unique dy r (yv.symm ▸ s))

#print axioms cyclic_support_potential
#print axioms cyclic_support_dual_potential
#print axioms couplingSupports_fderiv
#print axioms couplingSupports_unique
#print axioms couplingSupports_strict
end
end WassersteinHarmonicMapUniqueness
