import MathProofs.WassersteinRigidInteriorCorridor
import MathProofs.WassersteinLocalHarmonicPoleComparison

/-! Comparable-depth Harnack steps for arbitrary nonnegative radial-mean
functions, with the chains staying in a controlled enlarged boundary cap.
This supplies the one-scale step for a later dyadic depth estimate. -/
open Set Filter Metric MeasureTheory
open scoped Topology NNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean (d+1)

theorem InteriorThreeLegChain.localize {Ω : Set E} {x z y : E}
    {w L r s : ℝ} (h : InteriorThreeLegChain Ω x z w L) (hx : dist x y ≤ r)
    (hs : r+3*L+w < s) :
    InteriorThreeLegChain (Ω ∩ ball y s) x z w L := by
  obtain ⟨a,b,c,K,hK,a0,ab,bc,c1,p⟩ := h
  have k0 : 0 ≤ (K:ℝ) := K.coe_nonneg
  have size (f : ℝ → E) (hf : f ∈ ({a,b,c} : Set (ℝ → E))) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      dist (f t) (f 0) ≤ K := by
    have J := (p f hf).1.dist_le_mul t 0
    rw [Real.dist_eq,sub_zero,abs_of_nonneg ht.1] at J
    exact J.trans (by simpa using mul_le_mul_of_nonneg_left ht.2 k0)
  have aone := size a (by simp) 1 (by simp)
  have bone := size b (by simp) 1 (by simp)
  rw [a0,ab] at aone
  rw [bc] at bone
  have db : dist (b 0) y ≤ K+r := (dist_triangle _ x y).trans (add_le_add aone hx)
  have dc : dist (c 0) y ≤ K+(K+r) := (dist_triangle _ (b 0) y).trans (add_le_add bone db)
  refine ⟨a,b,c,K,hK,a0,ab,bc,c1,fun f hf ↦ ⟨(p f hf).1,?_⟩⟩
  intro t ht u hu
  have Dm : dist (f t) y ≤ 3*(K:ℝ)+r := by
    have S := size f hf t ht
    have T := dist_triangle (f t) (f 0) y
    rcases (by simpa only [mem_insert_iff,mem_singleton_iff] using hf :
      f = a ∨ f = b ∨ f = c) with h|h|h
    · subst f; rw [a0] at S T; linarith
    · subst f; linarith
    · subst f; linarith
  have D := dist_triangle u (f t) y
  have Du : dist u (f t) ≤ w := hu
  exact ⟨(p f hf).2 t ht hu,show dist u y < s by linarith⟩


theorem uniform_comparison_from_chain_in_any_domain
    {τ Λ C : ℝ} (τ0 : 0 < τ) :
    ∃ N > (0:ℝ),
    ∀ {Ω : Set E} {r : ℝ} (r0 : 0 < r) {x z : E} (h : InteriorThreeLegChain Ω x z (τ*r) (Λ*r))
      {u : E → ℝ} (step : ∀ x ∈ Ω, ∀ z ∈ Ω, dist x z ≤ τ*r/5 →
        closedBall z (τ*r) ⊆ Ω → u x ≤ (max 1 C)*u z), u x ≤ N*u z := by
  let A := 5*Λ/τ
  obtain ⟨n,hn⟩ := exists_nat_gt (max 1 A)
  have np : (0:ℝ) < n := zero_lt_one.trans ((le_max_left _ _).trans_lt hn)
  have n0 : 0 < n := by exact_mod_cast np
  let C' := max 1 C
  have C'0 : 0 < C' := zero_lt_one.trans_le (le_max_left _ _)
  let N := (C'^n)^3
  have N0 : 0 < N := by dsimp [N]; positivity
  refine ⟨N,N0,?_⟩
  intro Ω r r0 x z h u step
  obtain ⟨a,b,c,K,hK,a0,ab,bc,c1,H⟩ := h
  let s := τ*r/5
  have s0 : 0 < s := by dsimp [s]; positivity
  have len : (K:ℝ) ≤ (n:ℝ)*s := by
    have nt : 5*Λ < (n:ℝ)*τ := (div_lt_iff₀ τ0).mp ((le_max_right _ _).trans_lt hn)
    have l := mul_le_mul_of_nonneg_right nt.le r0.le
    dsimp [s]
    linarith only [l,hK]
  have st : 5*s = τ*r := by dsimp [s]; ring
  have cmp (f : ℝ → E) (hf : f ∈ ({a,b,c} : Set (ℝ → E))) :
      u (f 0) ≤ C'^n*u (f 1) :=
    harnack_lipschitz_path_bound C'0.le s0
      (fun a ha b hb dab bb ↦ step a ha b hb dab (by simpa only [st] using bb))
      f (H f hf).1.lipschitzOnWith
      (fun t ht ↦ by rw [st]; exact (H f hf).2 t ht) n0 len
  have A0 := cmp a (by simp)
  have B0 := cmp b (by simp)
  have C0' := cmp c (by simp)
  rw [a0,ab] at A0
  rw [bc] at B0
  rw [c1] at C0'
  calc
    _ ≤ C'^n*u (b 0) := A0
    _ ≤ C'^n*(C'^n*u (c 0)) := mul_le_mul_of_nonneg_left B0 (pow_nonneg C'0.le _)
    _ ≤ C'^n*(C'^n*(C'^n*u z)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left C0' (pow_nonneg C'0.le _))
        (pow_nonneg C'0.le _)
    _ = _ := by dsimp [N]; ring

theorem bounded_rigid_localized_harnack_step {Ω : Set E} (oΩ : IsOpen Ω)
    (bΩ : Bornology.IsBounded Ω) (ch : HasRigidLipschitzBoundaryCharts Ω)
    {η : ℝ} (η0 : 0 < η) :
    ∃ N > (0:ℝ), ∃ A > 1, ∃ r₀ > 0, ∀ y ∈ frontier Ω, ∀ r ∈ Ioo 0 r₀,
      ∀ x ∈ Ω, ∀ z ∈ Ω, dist x y ≤ r → dist z y ≤ r →
        η*r ≤ infDist x Ωᶜ → η*r ≤ infDist z Ωᶜ →
        ∀ {u : E → ℝ}, HasInteriorRadialMean (Ω ∩ ball y (A*r)) u →
          Integrable u volume → (∀ t, 0 ≤ u t) → u x ≤ N*u z := by
  obtain ⟨τ,τ0,Λ,Λ0,r₀,r0,paths⟩ := bounded_rigid_interior_three_leg_chains oΩ bΩ ch η0
  obtain ⟨C,C0,H⟩ := local_harnack_of_interior_radial_mean (d+1)
  obtain ⟨N,N0,NH⟩ := uniform_comparison_from_chain_in_any_domain (d:=d) (Λ:=Λ) (C:=C) τ0
  let A := 2+3*Λ+τ
  have A1 : 1 < A := by dsimp [A]; linarith
  refine ⟨N,N0,A,A1,r₀,r0,?_⟩
  intro y hy r hr x hx z hz xy zy xd zd u mean iu nu
  have chain := paths y hy r hr x hx z hz xy zy xd zd
  have loc := chain.localize xy (show r+3*(Λ*r)+τ*r < A*r by dsimp [A]; nlinarith [hr.1])
  apply NH hr.1 loc
  intro a _ b _ ab bb
  have eqR : 5*(τ*r/5) = τ*r := by ring
  exact (H mean iu nu a b (τ*r/5) (div_pos (mul_pos τ0 hr.1) (by norm_num)) ab (by rwa [eqR])).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (nu b))

#print axioms bounded_rigid_localized_harnack_step
#print axioms InteriorThreeLegChain.localize
end
end WassersteinHarmonicMapUniqueness
