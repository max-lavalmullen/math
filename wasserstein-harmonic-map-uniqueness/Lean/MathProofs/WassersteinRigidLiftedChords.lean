import MathProofs.WassersteinLiftedEpigraphDetour
import MathProofs.WassersteinRigidEpigraph

/-! A rigid graph chart admits one fixed inward direction for the
three-chord detour at every sufficiently short scale. -/
open Set
open scoped NNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 1600000
variable {d : ℕ}
local notation "X" => (Fin d → ℝ)
local notation "E" => SourceEuclidean (d+1)

theorem rigid_epigraph_has_fixed_lift (i : Fin (d+1)) (R : E ≃ₗᵢ[ℝ] E) (c : E)
    {g : X → ℝ} {K : ℝ≥0} (lg : LipschitzWith K g) :
    ∃ e : E, ∀ {t : ℝ}, 0 ≤ t → ∀ {x z : E}, ‖z‖ ≤ 1 →
      x ∈ sobRigidEpigraph i R c g → x+t • z ∈ sobRigidEpigraph i R c g →
      straightInterior (sobRigidEpigraph i R c g) x (t • e) ∧
      straightInterior (sobRigidEpigraph i R c g) (x+t • e) (t • z) ∧
      straightInterior (sobRigidEpigraph i R c g) (x+t • z) (t • e) := by
  let A := sobRigidChart i R c
  let L := (euclideanVerticalLinearEquiv i).trans R.toLinearEquiv
  obtain ⟨_,M,_,inv⟩ := sobRigidChart_lip i R c
  let C : ℝ := ((K:ℝ)+1)*(M:ℝ)
  let e : E := L (0,C)
  have c0 : 0 ≤ C := by dsimp [C]; positivity
  have step (p w : X×ℝ) : A (p+w) = A p+L w := by
    change L (p+w)+c = L p+c+L w
    rw [map_add]
    abel
  have coord (x w : E) : A.symm (x+w) = A.symm x+L.symm w := by
    apply A.injective
    rw [A.apply_symm_apply,step,A.apply_symm_apply,L.apply_symm_apply]
  have push (p w : X×ℝ) (hp : straightInterior (graphEpigraph g) p w) :
      straightInterior (sobRigidEpigraph i R c g) (A p) (L w) := by
    intro u hu
    have e : A p+u • L w = A (p+u • w) := by rw [step,map_smul]
    rw [e]
    change A.symm (A (p+u • w)) ∈ graphEpigraph g
    rw [A.symm_apply_apply]
    exact hp u hu
  refine ⟨e,?_⟩
  intro t ht x z hz hx hy
  let p := A.symm x
  let w := L.symm (t • z)
  have k : ‖w‖ ≤ (M:ℝ)*t := by
    have h := inv.dist_le_mul (x+t • z) x
    rw [coord,dist_eq_norm,add_sub_cancel_left,dist_eq_norm,add_sub_cancel_left,
      norm_smul,Real.norm_of_nonneg ht] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ M.coe_nonneg)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hz ht
  have w₁ : ‖w.1‖ ≤ (M:ℝ)*t := (norm_fst_le w).trans k
  have w₂ : |w.2| ≤ (M:ℝ)*t := (by simpa only [Real.norm_eq_abs] using norm_snd_le w :
      |w.2| ≤ ‖w‖).trans k
  have he : L (0,C*t) = t • e := by
    have k : ((0:X),C*t) = t • ((0:X),C) := by
      apply Prod.ext <;> simp [mul_comm,smul_eq_mul]
    rw [k,map_smul]
  have H₁ := push p (0,C*t) (epigraph_upward_chord (g:=g) (x:=p) hx (mul_nonneg c0 ht))
  have H₂ := push (p+(0,((K:ℝ)+1)*((M:ℝ)*t))) w
    (epigraph_lifted_chord lg hx (mul_nonneg M.coe_nonneg ht) w₁ w₂)
  have H₃ := push (A.symm (x+t • z)) (0,C*t)
    (epigraph_upward_chord (g:=g) hy (mul_nonneg c0 ht))
  have px : A p=x := A.apply_symm_apply _
  have wz : L w = t • z := L.apply_symm_apply _
  rw [px,he] at H₁
  rw [← mul_assoc,show ((K:ℝ)+1)*(M:ℝ)=C from rfl,step,px,he,wz] at H₂
  rw [A.apply_symm_apply,he] at H₃
  exact ⟨H₁,H₂,H₃⟩

theorem local_rigid_chart_has_buffered_lift {Ω W : Set E} {y : E}
    (oy : IsOpen W) (hy : y ∈ W) (i : Fin (d+1)) (R : E ≃ₗᵢ[ℝ] E) (c : E)
    {g : X → ℝ} {K : ℝ≥0} (lg : LipschitzWith K g)
    (eq : Ω ∩ W = sobRigidEpigraph i R c g ∩ W) :
    ∃ (e : E) (b δ : ℝ), 0 < b ∧ 0 < δ ∧ ∀ {t : ℝ}, 0 ≤ t → t ≤ δ →
      ∀ {x z : E}, x ∈ Metric.ball y b → ‖z‖ ≤ 1 → x ∈ Ω → x+t • z ∈ Ω →
      straightInterior Ω x (t • e) ∧
      straightInterior Ω (x+t • e) (t • z) ∧
      straightInterior Ω (x+t • z) (t • e) := by
  obtain ⟨r,r0,rr⟩ := Metric.isOpen_iff.mp oy y hy
  obtain ⟨e,H⟩ := rigid_epigraph_has_fixed_lift i R c lg
  let b := r/2
  let B := ‖e‖+1
  let δ := b/B
  have b0 : 0 < b := by dsimp [b]; positivity
  have B0 : 0 < B := by dsimp [B]; positivity
  refine ⟨e,b,δ,b0,div_pos b0 B0,?_⟩
  intro t ht htδ x z xnear hz hx hy'
  have tb : t*B ≤ b := (le_div_iff₀ B0).mp htδ
  have wb (w : E) (hw : ‖w‖ ≤ t*B) : x+w ∈ W := by
    apply rr
    change dist (x+w) y < r
    have near : dist x y < b := xnear
    have tri := dist_triangle (x+w) x y
    have dd : dist (x+w) x = ‖w‖ := by rw [dist_eq_norm,add_sub_cancel_left]
    rw [dd] at tri
    dsimp [b] at near tb
    linarith [hw.trans tb]
  have NZ (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) : ‖u • (t • z)‖ ≤ t := by
    rw [smul_smul,norm_smul,Real.norm_of_nonneg (mul_nonneg hu.1 ht)]
    exact ((mul_le_mul_of_nonneg_left hz (mul_nonneg hu.1 ht)).trans
      (by simpa only [mul_one,one_mul] using mul_le_mul_of_nonneg_right hu.2 ht))
  have NE (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) : ‖u • (t • e)‖ ≤ t*‖e‖ := by
    rw [smul_smul,norm_smul,Real.norm_of_nonneg (mul_nonneg hu.1 ht)]
    exact mul_le_mul_of_nonneg_right
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hu.2 ht) (norm_nonneg _)
  have Nz : ‖t • z‖ ≤ t := by simpa only [one_smul] using NZ 1 ⟨zero_le_one,le_rfl⟩
  have Ne : ‖t • e‖ ≤ t*‖e‖ := by simpa only [one_smul] using NE 1 ⟨zero_le_one,le_rfl⟩
  have xW : x ∈ W := by
    rw [← add_zero x]
    exact wb 0 (by simpa only [norm_zero] using mul_nonneg ht B0.le)
  have yW : x+t • z ∈ W := wb _ (Nz.trans (by dsimp [B]; nlinarith [mul_nonneg ht (norm_nonneg e)]))
  have ex : x ∈ sobRigidEpigraph i R c g := (show x ∈ sobRigidEpigraph i R c g ∩ W
    from eq ▸ ⟨hx,xW⟩).1
  have ey : x+t • z ∈ sobRigidEpigraph i R c g :=
    (show x+t • z ∈ sobRigidEpigraph i R c g ∩ W from eq ▸ ⟨hy',yW⟩).1
  obtain ⟨a₁,a₂,a₃⟩ := H ht hz ex ey
  have cv (p : E) (hp : p ∈ sobRigidEpigraph i R c g) (hW : p ∈ W) : p ∈ Ω :=
    (show p ∈ Ω ∩ W from eq.symm ▸ ⟨hp,hW⟩).1
  refine ⟨fun u hu ↦ cv _ (a₁ u hu) (wb _ ((NE u hu).trans ?_)),
    fun u hu ↦ cv _ (a₂ u hu) ?_,fun u hu ↦ cv _ (a₃ u hu) ?_⟩
  · dsimp [B]; nlinarith
  · rw [add_assoc]
    exact wb _ ((norm_add_le _ _).trans (by dsimp [B]; nlinarith [Ne,NZ u hu]))
  · rw [add_assoc]
    exact wb _ ((norm_add_le _ _).trans (by dsimp [B]; nlinarith [Nz,NE u hu]))

#print axioms rigid_epigraph_has_fixed_lift
#print axioms local_rigid_chart_has_buffered_lift
end
end WassersteinHarmonicMapUniqueness
