import MathProofs.WassersteinFlatChartGeometry

/-! Concrete nested flat caps satisfy the four support hypotheses needed
to test the chart equation with tangential difference quotients. -/
open Set Filter Metric MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped Topology ContDiff InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean (d+1)
local notation "X" => SourceEuclidean d

def flatPositiveSide (i : Fin (d+1)) : Set E :=
  {x | 0 < ((rellichVerticalSplit i).symm x).2}

theorem flatPositiveSide_tangent (i : Fin (d+1)) (z : X) (x : E) :
    x + rellichVerticalSplit i (z,0) ∈ flatPositiveSide i ↔ x ∈ flatPositiveSide i :=
  positive_flat_height_translate_tangent i x z

theorem nested_flat_DQ_support (i : Fin (d+1)) (z : X) (c : E) {r : ℝ}
    (r0 : 0 < r) (small : ‖rellichVerticalSplit i (z,0)‖ < r)
    {G K : Set E}
    (geom : ∀ x ∈ ball c (3*r), x ∈ G ↔ x ∈ flatPositiveSide i)
    (ks : K ⊆ closedBall c r) :
    let a := rellichVerticalSplit i (z,0)
    let S := flatPositiveSide i ∩ ball c (2*r)
    let D := G ∩ ball c (3*r)
    G ∩ K ⊆ S ∧
    ((fun x => x+a) ⁻¹' G) ∩ K ⊆ S ∧
    S ⊆ D ∧ (fun x => x-a) ⁻¹' S ⊆ D := by
  let a := rellichVerticalSplit i (z,0)
  let S := flatPositiveSide i ∩ ball c (2*r)
  let D := G ∩ ball c (3*r)
  change G ∩ K ⊆ S ∧ ((fun x => x+a) ⁻¹' G) ∩ K ⊆ S ∧
    S ⊆ D ∧ (fun x => x-a) ⁻¹' S ⊆ D
  have tri (x : E) : dist (x+a) c ≤ dist x c + ‖a‖ := by
    calc
      dist (x+a) c ≤ dist (x+a) x + dist x c := dist_triangle _ _ _
      _ = _ := by rw [dist_eq_norm (x+a) x,add_sub_cancel_left]; ring
  have k2 (x : E) (hx : x ∈ K) : x ∈ ball c (2*r) :=
    show dist x c < _ from lt_of_le_of_lt (show dist x c ≤ r from ks hx) (by linarith)
  have k3 (x : E) (hx : x ∈ K) : x ∈ ball c (3*r) :=
    show dist x c < _ from lt_of_le_of_lt (show dist x c ≤ r from ks hx) (by linarith)
  refine ⟨?_,?_,?_,?_⟩
  · intro x hx
    exact ⟨(geom x (k3 x hx.2)).mp hx.1,k2 x hx.2⟩
  · intro x hx
    have ga : x+a ∈ ball c (3*r) := by
      have dx : dist x c ≤ r := ks hx.2
      have da := tri x
      have sm : ‖a‖ < r := small
      exact lt_of_le_of_lt da (by linarith)
    exact ⟨(flatPositiveSide_tangent i z x).mp ((geom _ ga).mp hx.1),k2 x hx.2⟩
  · intro x hx
    have c3 : x ∈ ball c (3*r) :=
      show dist x c < _ from lt_of_lt_of_le (show dist x c < 2*r from hx.2) (by linarith)
    exact ⟨(geom _ c3).mpr hx.1,c3⟩
  · intro x hx
    have hS : x-a ∈ S := hx
    have ds : dist (x-a) c < 2*r := hS.2
    have dx := tri (x-a)
    rw [sub_add_cancel] at dx
    have sm : ‖a‖ < r := small
    have c3 : x ∈ ball c (3*r) := lt_of_le_of_lt dx (by linarith)
    have xH : x ∈ flatPositiveSide i := by
      have h := (flatPositiveSide_tangent i z (x-a)).mpr hS.1
      simpa only [show rellichVerticalSplit i (z,0) = a from rfl,sub_add_cancel] using h
    exact ⟨(geom _ c3).mpr xH,c3⟩

#print axioms nested_flat_DQ_support
end
end WassersteinHarmonicMapUniqueness
