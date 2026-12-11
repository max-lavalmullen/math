import MathProofs.PersuasionDirectReference

/-! Normalization and quantitative simplex-relative erosion of perturbed direct schemes. -/

open scoped BigOperators
namespace JointPriorBiasPersuasion
open Set Metric
noncomputable section
variable {I A : Type*} [Fintype I] [Fintype A]

theorem columnTotal_affine (x y : I → ℝ) (c d : ℝ) :
    columnTotal (c • x + d • y) = c * columnTotal x + d * columnTotal y := by
  unfold columnTotal
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]

theorem columnTotal_nonneg {q : I → ℝ} (hq : ∀ i, 0 ≤ q i) : 0 ≤ columnTotal q :=
  Finset.sum_nonneg fun i _ ↦ hq i

theorem columnTotal_pos [Nonempty I] {q : I → ℝ} (hq : ∀ i, 0 < q i) : 0 < columnTotal q :=
  Finset.sum_pos (fun i _ ↦ hq i) Finset.univ_nonempty

theorem columnTotal_eq_zero_forces_zero {q : I → ℝ} (hq : ∀ i, 0 ≤ q i)
    (hz : columnTotal q = 0) : q = 0 := by
  funext i
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ hq j)).mp hz i (Finset.mem_univ i)

theorem normalizedColumn_mem {q : I → ℝ} (hq : ∀ i, 0 ≤ q i) (h : 0 < columnTotal q) :
    normalizedColumn q ∈ likelihoodSimplex I := by
  refine ⟨fun i ↦ div_nonneg (hq i) h.le,?_⟩
  change (∑ i, q i / columnTotal q) = 1
  rw [← Finset.sum_div, ← show columnTotal q = ∑ i, q i from rfl, div_self h.ne']

theorem normalizedColumn_weakCell (μ q : I → ℝ) (α : ℝ) (u : A → I → ℝ) (a : A)
    (hn : ∀ i, 0 ≤ q i) (hp : 0 < columnTotal q) (hw : weaklyWins μ α u a q) :
    normalizedColumn q ∈ weakCell μ α u a := by
  refine ⟨normalizedColumn_mem hn hp,?_⟩
  intro b
  have h : normalizedColumn q = (columnTotal q)⁻¹ • q := by
    funext i
    simp [normalizedColumn, div_eq_mul_inv, mul_comm]
  rw [h, likelihood_score_smul, likelihood_score_smul]
  exact mul_le_mul_of_nonneg_left (hw b) (inv_nonneg.mpr hp.le)

theorem column_le_card (x : A → I → ℝ) (hr : DirectRows x) (a : A) :
    columnTotal (x a) ≤ (Fintype.card I : ℝ) := by
  unfold columnTotal
  calc
    _ ≤ ∑ _ : I, (1:ℝ) := Finset.sum_le_sum fun i _ ↦
      (Finset.single_le_sum (fun b _ ↦ hr.1 b i) (Finset.mem_univ a)).trans_eq (hr.2 i)
    _ = _ := by simp

theorem normalized_mix_weight [Nonempty I] (μ : I → ℝ) (α e : ℝ) (u : A → I → ℝ)
    (a : A) (x y : A → I → ℝ) (hxr : DirectRows x) (hyr : DirectRows y)
    (hxw : weaklyWins μ α u a (x a)) (hyw : weaklyWins μ α u a (y a))
    (hyn : ∀ i, 0 < y a i) (he : 0 < e) (he' : e ≤ 1) :
    let z := (1-e) • x a + e • y a
    ∃ p ∈ weakCell μ α u a, ∃ w : ℝ, e * columnTotal (y a) / (Fintype.card I : ℝ) ≤ w ∧
      w ≤ 1 ∧ normalizedColumn z = (1-w) • p + w • normalizedColumn (y a) := by
  intro z
  have he₀ : 0 ≤ 1-e := sub_nonneg.mpr he'
  have hx0 := columnTotal_nonneg (hxr.1 a)
  have hy0 := columnTotal_pos hyn
  have htot : columnTotal z = (1-e)*columnTotal (x a) + e*columnTotal (y a) :=
    columnTotal_affine _ _ _ _
  have hm : 0 < columnTotal z := by rw [htot]; exact add_pos_of_nonneg_of_pos (mul_nonneg he₀ hx0) (mul_pos he hy0)
  have hcard : columnTotal z ≤ (Fintype.card I : ℝ) := by
    rw [htot]
    calc
      _ ≤ (1-e)*(Fintype.card I : ℝ) + e*(Fintype.card I : ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_left (column_le_card x hxr a) he₀)
          (mul_le_mul_of_nonneg_left (column_le_card y hyr a) he.le)
      _ = _ := by ring
  let w := e*columnTotal (y a)/columnTotal z
  have hw₀ : e * columnTotal (y a) / (Fintype.card I : ℝ) ≤ w :=
    div_le_div_of_nonneg_left (mul_nonneg he.le hy0.le) hm hcard
  have hw₁ : w ≤ 1 := (div_le_one hm).mpr (by rw [htot]; linarith [mul_nonneg he₀ hx0])
  by_cases hn : columnTotal (x a) = 0
  · have heq := columnTotal_eq_zero_forces_zero (hxr.1 a) hn
    refine ⟨normalizedColumn (y a), normalizedColumn_weakCell μ _ α u a
      (fun i ↦ (hyn i).le) hy0 hyw, w, hw₀, hw₁, ?_⟩
    have hw : w = 1 := by
      unfold w
      rw [htot, hn, mul_zero, zero_add, div_self (mul_pos he hy0).ne']
    rw [hw]
    funext i
    change ((1-e) * x a i + e * y a i) / columnTotal z =
      (1-1)*normalizedColumn (y a) i + 1*normalizedColumn (y a) i
    rw [heq, htot, hn]
    simp only [Pi.zero_apply, mul_zero, zero_add, sub_self, one_mul, normalizedColumn]
    field_simp [he.ne', hy0.ne']
    ring
  · have hx1 := hx0.lt_of_ne (Ne.symm hn)
    refine ⟨normalizedColumn (x a), normalizedColumn_weakCell μ _ α u a (hxr.1 a) hx1 hxw,
      w, hw₀, hw₁, ?_⟩
    funext i
    change ((1-e)*x a i + e*y a i)/columnTotal z =
      (1-w)*(x a i/columnTotal (x a)) + w*(y a i/columnTotal (y a))
    dsimp [w]
    field_simp [hm.ne', hx1.ne', hy0.ne']
    rw [htot]
    ring

theorem normalized_strict_reference_ball (μ q : I → ℝ) (α : ℝ) (u : A → I → ℝ) (a : A)
    [Nonempty I] (hp : ∀ i, 0 < q i) (hw : strictlyWins μ α u a q) :
    ∃ r > 0, ∀ v, columnTotal v = 1 → ‖v-normalizedColumn q‖ ≤ r →
      v ∈ weakCell μ α u a := by
  have hm := columnTotal_pos hp
  have hmem : normalizedColumn q ∈ {v : I → ℝ | strictlyWins μ α u a v ∧ ∀ i, 0 < v i} := by
    refine ⟨?_, fun i ↦ div_pos (hp i) hm⟩
    have h : normalizedColumn q = (columnTotal q)⁻¹ • q := by
      funext i
      simp [normalizedColumn, div_eq_mul_inv, mul_comm]
    rw [h]
    exact (strictlyWins_smul μ q α _ u a (inv_pos.mpr hm)).mpr hw
  obtain ⟨s,hs,hsb⟩ := Metric.isOpen_iff.mp (strictlyWins_open μ α u a) _ hmem
  refine ⟨s/2, by linarith, fun v hv hd ↦ ?_⟩
  have hvs : v ∈ Metric.ball (normalizedColumn q) s := by
    rw [Metric.mem_ball,dist_eq_norm]
    linarith
  have hv' := hsb hvs
  exact ⟨⟨fun i ↦ (hv'.2 i).le, hv⟩, strictlyWins_weaklyWins μ α u a v hv'.1⟩

theorem affine_normalized_mix_contains_ball {C : Set (I → ℝ)}
    (hC : Convex ℝ C) {p q : I → ℝ} (hp : p ∈ C) (hp' : columnTotal p = 1)
    (hq : columnTotal q = 1) {w r : ℝ} (hw : 0 < w) (hw₁ : w ≤ 1)
    (hr : ∀ v, columnTotal v = 1 → ‖v-q‖ ≤ r → v ∈ C) :
    ∀ v, columnTotal v = 1 → ‖v-((1-w) • p + w • q)‖ ≤ w*r → v ∈ C := by
  intro v hv hnorm
  let d := v - ((1-w) • p + w • q)
  let q' := q + w⁻¹ • d
  have hdt : columnTotal d = 0 := by
    have : columnTotal ((1-w) • p + w • q) = 1 := by
      rw [columnTotal_affine,hp',hq]
      ring
    change (∑ i, (v-((1-w) • p + w • q)) i) = 0
    simp only [Pi.sub_apply, Finset.sum_sub_distrib]
    change columnTotal v - columnTotal ((1-w) • p + w • q) = 0
    rw [hv,this,sub_self]
  have hqt : columnTotal q' = 1 := by
    rw [show q' = (1:ℝ) • q + w⁻¹ • d by simp [q']]
    rw [columnTotal_affine,hq,hdt]; ring
  have hqd : ‖q'-q‖ ≤ r := by
    rw [show q'-q = w⁻¹ • d by dsimp [q']; abel, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw.le)]
    rw [← div_eq_inv_mul]
    exact (div_le_iff₀ hw).mpr (by simpa [d,mul_comm] using hnorm)
  have hqc := hr _ hqt hqd
  have hmix := hC hp hqc (sub_nonneg.mpr hw₁) hw.le (by ring : 1-w+w=1)
  have heq : (1-w) • p + w • q' = v := by
    funext i
    change (1-w)*p i + w*(q i + w⁻¹*(v i-((1-w)*p i+w*q i))) = v i
    field_simp [hw.ne']
    ring
  exact heq ▸ hmix

#print axioms normalized_mix_weight
#print axioms normalized_strict_reference_ball
#print axioms affine_normalized_mix_contains_ball

end
end JointPriorBiasPersuasion
