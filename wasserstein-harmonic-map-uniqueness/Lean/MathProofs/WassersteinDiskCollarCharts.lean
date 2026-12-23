import MathProofs.WassersteinDiskCollarGeometry
import MathProofs.WassersteinVerticalCoordinates

/-! The disk cutoff's entire thin annulus is covered by four genuine
measure-preserving inward chart strips. -/
open MeasureTheory MeasureTheory.Measure Set
open scoped Topology InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
local notation "E" => SourceEuclidean 2
local notation "X" => (Fin 1 → ℝ)
local notation "ν" => (Measure.prod (volume : Measure X) (volume : Measure ℝ))

def diskCollarIsometry (b : Bool) : E ≃ₗᵢ[ℝ] E :=
  if b then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ E

def diskCollarChart (i : Fin 2) (b : Bool) : X × ℝ → E :=
  diskCollarIsometry b ∘ vertical_coord i

def diskCollarBase : Set X := {x | (x 0)^2 < (3:ℝ)/4}

def diskCollarEdge (x : X) : ℝ := -Real.sqrt (1-(x 0)^2)

theorem diskCollarBase_measurable : MeasurableSet diskCollarBase :=
  measurableSet_lt ((measurable_pi_apply 0).pow_const 2) measurable_const

theorem diskCollarEdge_measurable : Measurable diskCollarEdge :=
  (Real.continuous_sqrt.measurable.comp (measurable_const.sub ((measurable_pi_apply 0).pow_const 2))).neg

theorem diskCollarChart_preserving (i : Fin 2) (b : Bool) :
    MeasurePreserving (diskCollarChart i b) ν (volume : Measure E) :=
  (diskCollarIsometry b).measurePreserving.comp (vertical_coord_measurePreserving i)

theorem diskCollarChart_line (i : Fin 2) (b : Bool) (x : X) (t : ℝ) :
    diskCollarChart i b (x,t) = diskCollarChart i b (x,0) +
      t • diskCollarIsometry b (EuclideanSpace.single i 1) := by
  simp only [diskCollarChart,Function.comp_apply,vertical_coord_line i x t,map_add,map_smul]

theorem diskCollarChart_norm (i : Fin 2) (b : Bool) (x : X) (t : ℝ) :
    ‖diskCollarChart i b (x,t)‖^2 = (x 0)^2+t^2 := by
  change ‖diskCollarIsometry b (vertical_coord i (x,t))‖^2 = _
  rw [(diskCollarIsometry b).norm_map, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succAbove _ i]
  simp [vertical_coord, Fin.insertNth_apply_succAbove, Real.norm_eq_abs, sq_abs,add_comm]

theorem diskCollarChart_inward (i : Fin 2) (b : Bool) {x : X} (hx : x ∈ diskCollarBase)
    {t : ℝ} (ht : t ∈ Ioc (0:ℝ) (1/4)) :
    diskCollarChart i b (x,t + diskCollarEdge x) ∈ Metric.ball (0:E) 1 := by
  let q := Real.sqrt (1-(x 0)^2)
  have bx : (x 0)^2 < (3:ℝ)/4 := hx
  have qs : q^2 = 1-(x 0)^2 := Real.sq_sqrt (by linarith)
  have ql : (1:ℝ)/2 ≤ q := Real.le_sqrt_of_sq_le (by linarith)
  have hb : |t-q| < q := abs_lt.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have C := pow_lt_pow_left₀ hb (abs_nonneg _) (by decide : (2:ℕ) ≠ 0)
  rw [sq_abs] at C
  have J := diskCollarChart_norm i b x (t+diskCollarEdge x)
  change _ = (x 0)^2+(t + -q)^2 at J
  rw [Metric.mem_ball, dist_zero_right]
  by_contra! H
  have Z := pow_le_pow_left₀ (by norm_num : 0 ≤ (1:ℝ)) H 2
  nlinarith [show t + -q = t-q by ring]

theorem diskCollarChart_boundary (i : Fin 2) (b : Bool) {x : X} (hx : x ∈ diskCollarBase) :
    diskCollarChart i b (x,diskCollarEdge x) ∈ Metric.sphere (0:E) 1 := by
  have bx : (x 0)^2 < (3:ℝ)/4 := hx
  have q := Real.sq_sqrt (show 0 ≤ 1-(x 0)^2 by linarith)
  have J := diskCollarChart_norm i b x (diskCollarEdge x)
  change _ = (x 0)^2+(-Real.sqrt (1-(x 0)^2))^2 at J
  rw [neg_sq,q] at J
  rw [Metric.mem_sphere,dist_zero_right]
  nlinarith [norm_nonneg (diskCollarChart i b (x,diskCollarEdge x))]

theorem diskCollarChart_covers {δ : ℝ} (hd : δ ≤ (1:ℝ)/4) {p : E}
    (hp : 0 < 1-‖p‖^2 ∧ 1-‖p‖^2 ≤ 2*δ) :
    ∃ i : Fin 2, ∃ b : Bool, ∃ x ∈ diskCollarBase, ∃ t ∈ Ioc (0:ℝ) (4*δ),
      p = diskCollarChart i b (x,t+diskCollarEdge x) := by
  have np : ‖p‖^2 = (p 0)^2+(p 1)^2 := by
    rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
    simp [Real.norm_eq_abs,sq_abs]
  have H := disk_collar_choose_chart (x := p 0) (y := p 1) hd (by simpa only [np] using hp)
  suffices aux : ∀ (i j : Fin 2), i.succAbove (0:Fin 1) = j →
      (1:ℝ)/2 ≤ |p i| → (p j)^2 < 3/4 →
      0 < Real.sqrt (1-(p j)^2)-|p i| →
      Real.sqrt (1-(p j)^2)-|p i| ≤ 4*δ →
      ∃ b : Bool, ∃ x ∈ diskCollarBase, ∃ t ∈ Ioc (0:ℝ) (4*δ),
        p = diskCollarChart i b (x,t+diskCollarEdge x) by
    rcases H with ⟨v,s,p₀,pδ⟩ | ⟨v,s,p₀,pδ⟩
    · exact ⟨1,aux 1 0 (by decide) v s p₀ pδ⟩
    · exact ⟨0,aux 0 1 (by decide) v s p₀ pδ⟩
  intro i j ij _ sj pt bt
  let t := Real.sqrt (1-(p j)^2)-|p i|
  by_cases s : p i ≤ 0
  · let x : X := fun _ ↦ p j
    refine ⟨false,x,sj,t,⟨pt,bt⟩,?_⟩
    have ht : t+diskCollarEdge x = p i := by
      simp [t,x,diskCollarEdge,abs_of_nonpos s]
    rw [ht]
    change p = vertical_coord i (x,p i)
    ext k
    by_cases ki : k = i
    · subst k; simp [vertical_coord]
    · obtain ⟨a,rfl⟩ := Fin.exists_succAbove_eq ki
      have a₀ : a = 0 := Subsingleton.elim _ _
      subst a
      change p (i.succAbove 0) = i.insertNth (α := fun _ ↦ ℝ) (p i) x (i.succAbove 0)
      rw [Fin.insertNth_apply_succAbove]
      simpa only [x,neg_neg] using congrArg (fun j : Fin 2 ↦ p j) ij
  · let x : X := fun _ ↦ -p j
    have sx : x ∈ diskCollarBase := by simpa [diskCollarBase,x] using sj
    refine ⟨true,x,sx,t,⟨pt,bt⟩,?_⟩
    have ht : t+diskCollarEdge x = -p i := by
      simp [t,x,diskCollarEdge,abs_of_pos (lt_of_not_ge s)]; ring
    rw [ht]
    change p = -vertical_coord i (x,-p i)
    ext k
    by_cases ki : k = i
    · subst k; simp [vertical_coord]
    · obtain ⟨a,rfl⟩ := Fin.exists_succAbove_eq ki
      have a₀ : a = 0 := Subsingleton.elim _ _
      subst a
      change p (i.succAbove 0) = -(i.insertNth (α := fun _ ↦ ℝ) (-p i) x (i.succAbove 0))
      rw [Fin.insertNth_apply_succAbove]
      simpa only [x,neg_neg] using congrArg (fun j : Fin 2 ↦ p j) ij

#print axioms diskCollarChart_preserving
#print axioms diskCollarChart_inward
#print axioms diskCollarChart_boundary
#print axioms diskCollarChart_covers
end
end WassersteinHarmonicMapUniqueness
