import MathProofs.ThreeWiseFour.BoxRetains

namespace MathProofs.ConcaveCoverage.Box
open scoped BigOperators
open Finset
noncomputable section

def penalty19 (c : ℤ) (k : Option M) (x : IV) : ℤ := c * penalty k x

def branch19 (c : ℤ) (k : Option M) : Prop :=
  match k with
  | none => c ≤ 0
  | some j => 0 ≤ c ∧ parityEven j = true

instance (c : ℤ) (k : Option M) : Decidable (branch19 c k) := by
  cases k <;> unfold branch19 <;> infer_instance

def corner19 (v : Ray) (c : ℤ) (z : Plane) (k : Option M) (x : IV) : Prop :=
  19 * 64^3 * dualNumerator z x ≤ 27 * z 5 * (totalProduct v x - penalty19 c k x)

instance (v : Ray) (c : ℤ) (z : Plane) (k : Option M) (x : IV) :
    Decidable (corner19 v c z k x) := by unfold corner19; infer_instance

def leaf19 (v : Ray) (c : ℤ) (lo hi : IV) (k : Option M) (z : Plane) : Prop :=
  branch19 c k ∧ planesValid v z ∧ ∀ j : M, corner19 v c z k (probe lo hi j)

instance (v : Ray) (c : ℤ) (lo hi : IV) (k : Option M) (z : Plane) :
    Decidable (leaf19 v c lo hi k z) := by unfold leaf19; infer_instance

def tree19 (v : Ray) (c : ℤ) (lo hi : IV) : GridTree → Prop
  | .leaf k z => leaf19 v c lo hi k z
  | .split i t l r => lo i ≤ t ∧ t ≤ hi i ∧
    tree19 v c lo (Function.update hi i t) l ∧ tree19 v c (Function.update lo i t) hi r

theorem covers19 {v : Ray} {c : ℤ} {lo hi : IV} {tree : GridTree}
    (h : tree19 v c lo hi tree) (x : RV)
    (hx : ∀ i, asReal lo i ≤ x i ∧ x i ≤ asReal hi i) :
    ∃ a d : IV, ∃ k z, leaf19 v c a d k z ∧
      ∀ i, asReal a i ≤ x i ∧ x i ≤ asReal d i := by
  induction tree generalizing lo hi with
  | leaf k z => exact ⟨lo,hi,k,z,h,hx⟩
  | split j t l r ihl ihr =>
    rw [tree19] at h
    by_cases ht : x j ≤ (t : ℝ)/64
    · apply ihl h.2.2.1
      intro i
      by_cases hi : i=j
      · subst i
        simpa [asReal] using ⟨(hx j).1,ht⟩
      · simpa [asReal,Function.update_of_ne hi] using hx i
    · apply ihr h.2.2.2
      intro i
      by_cases hi : i=j
      · subst i
        simpa [asReal] using ⟨le_of_not_ge ht,(hx j).2⟩
      · simpa [asReal,Function.update_of_ne hi] using hx i

theorem corner_cast19 {v : Ray} {c : ℤ} {z : Plane} {k : Option M} {x : IV}
    (h : corner19 v c z k x) :
    0 ≤ 27*(z 5 : ℝ)*(realProduct v (asReal x)-(c:ℝ)*realPenalty k (asReal x)) -
      19*realPlane z (asReal x) := by
  have hh : (19:ℝ)*64^3*(dualNumerator z x : ℝ) ≤
    27*(z 5 : ℝ)*((totalProduct v x : ℝ)-(c:ℝ)*(penalty k x : ℝ)) := by
    unfold corner19 penalty19 at h
    exact_mod_cast h
  rw [total_scale, penalty_scale, plane_scale] at hh
  have h' : 0 ≤ (64:ℝ)^4 *
      (27*(z 5 : ℝ)*(realProduct v (asReal x)-(c:ℝ)*realPenalty k (asReal x)) -
        19*realPlane z (asReal x)) := by nlinarith only [hh]
  exact nonneg_of_mul_nonneg_right h' (by positivity)

theorem leaf_real19 {v : Ray} {c : ℤ} {lo hi : IV} {k : Option M} {z : Plane}
    (h : leaf19 v c lo hi k z) (x : RV)
    (hx : ∀ i, asReal lo i ≤ x i ∧ x i ≤ asReal hi i) :
    19 * realPlane z x ≤ 27 * (z 5 : ℝ) * (realProduct v x - (c:ℝ)*realPenalty k x) := by
  let F := fun x : RV => (27*(z 5 : ℝ))*(realProduct v x-(c:ℝ)*realPenalty k x)-19*realPlane z x
  have hprod : AffineInEach (realProduct v) :=
    affine_sum univ _ fun j _ => (affine_productCell (b j)).smul (v j : ℝ)
  have hpen : AffineInEach (realPenalty k) := by
    cases k with
    | none => exact affine_const 0
    | some j => exact affine_productCell (b j)
  have hplane : AffineInEach (realPlane z) :=
    (affine_const _).add (affine_sum univ _ fun j _ => (affine_coordinate j).smul _)
  have hF : AffineInEach F :=
    ((hprod.sub (hpen.smul (c:ℝ))).smul _).sub (hplane.smul 19)
  have q : 0 ≤ F x := nonneg_box hF _ _ _ hx (by
    intro y hy
    classical
    obtain ⟨j,hj⟩ := corners_exhaust (fun i => decide (y i = asReal hi i))
    have hyj : y = asReal (probe lo hi j) := by
      funext i
      have hi' := hj i
      change y i = (↑(if b j i then hi i else lo i) : ℝ)/64
      rw [hi']
      by_cases ey : y i = asReal hi i
      · rw [if_pos (by simp [ey])]
        exact ey
      · have el := (hy i).resolve_right ey
        rw [if_neg (by simp [ey])]
        exact el
    rw [hyj]
    exact corner_cast19 (h.2.2 j))
  exact sub_nonneg.mp q

theorem parity_bound19 {v : Ray} {c : ℤ} {k : Option M} (h : branch19 c k)
    (hc : c = signedMass v) (x : RV) (d : ℝ) (hd : 0 ≤ d)
    (hm : ∀ j : M, parityEven j = true → d ≤ productCell (b j) x) :
    realProduct v x - (c:ℝ)*realPenalty k x ≤ realProduct v x - d * (signedMass v : ℝ) := by
  rw [←hc]
  apply sub_le_sub_left
  cases k with
  | none =>
    have hn : (c:ℝ) ≤ 0 := by exact_mod_cast (show c ≤ 0 from h)
    simpa [realPenalty] using mul_nonpos_of_nonneg_of_nonpos hd hn
  | some j =>
    obtain ⟨hn,hj⟩ : 0 ≤ c ∧ parityEven j=true := h
    simpa [realPenalty,mul_comm] using mul_le_mul_of_nonneg_left (hm j hj)
      (show (0:ℝ)≤(c:ℝ) by exact_mod_cast hn)

theorem tree_retains19 {v : Ray} {c : ℤ} {T : GridTree}
    (h : tree19 v c (fun _ => 0) (fun _ => 64) T) (hc : c = signedMass v)
    (x : RV) (p : M → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (hp : ∀ j, 0 ≤ p j) (hp1 : ∑ j, p j = 1)
    (hpx : ∀ i, ∑ j, p j * bit j i = x i)
    (d : ℝ) (hd : 0 ≤ d) (hm : ∀ j : M, parityEven j = true → d ≤ productCell (b j) x) :
    (19/27:ℝ) * (∑ j, p j * (v j : ℝ)) ≤ realProduct v x - d * (signedMass v : ℝ) := by
  obtain ⟨lo,hi,k,z,hl,hx'⟩ := covers19 h x (by simpa [asReal] using hx)
  have v1 := dual_bound hl.2.1 p x hp hp1 hpx
  have v2 := leaf_real19 hl x hx'
  have v3 := parity_bound19 hl.1 hc x d hd hm
  have hz : 0 < (z 5 : ℝ) := by exact_mod_cast hl.2.1.1
  apply le_trans _ v3
  apply le_of_mul_le_mul_left _ hz
  nlinarith only [v1,v2]

#print axioms tree_retains19
end
end MathProofs.ConcaveCoverage.Box
