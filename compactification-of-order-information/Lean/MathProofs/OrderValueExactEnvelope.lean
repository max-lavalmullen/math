import MathProofs.OrderValueDoubleCutoff
namespace OrderValue
noncomputable section

theorem two_cutoff_envelope {n : ℕ} (X : Law n) (t u l h : ℝ)
    (ht : t<u) (hu : 0≤u) (hul : u≤l) (hlh : l≤h) :
    let mid := (l+h)/2
    let s := (cap X u-cap X t)/(u-t)
    let E := mu X-cap X u
    tentMean X l h≤(h-l)*s ∧
    (mid-u)*tentMean X l h≤(h-l)*E ∧
    mid+max 0 (E-(mid-u)*s)≤stop X mid := by
  dsimp only
  let mid := (l+h)/2
  let s := (cap X u-cap X t)/(u-t)
  let E := mu X-cap X u
  have D : 0<u-t := sub_pos.mpr ht
  have A := tent_increment X t u l h ht.le hul hlh
  have B := (tent_cap_and_excess X u l h hu hul hlh).2
  have C := call_increment X t u mid ht.le (by dsimp [mid]; linarith only [hul,hlh])
  have S : (u-t)*s=cap X u-cap X t := by
    dsimp [s]
    field_simp
  change tentMean X l h≤(h-l)*s ∧
    (mid-u)*tentMean X l h≤(h-l)*E ∧ mid+max 0 (E-(mid-u)*s)≤stop X mid
  refine ⟨?_,B,?_⟩
  · apply le_of_mul_le_mul_left _ D
    calc
      _ ≤ (h-l)*(cap X u-cap X t) := A
      _ = _ := by rw [←S]; ring
  · suffices max 0 (E-(mid-u)*s)≤stop X mid-mid by linarith only [this]
    refine max_le (sub_nonneg.mpr (stop_ge_level X mid)) ?_
    apply le_of_mul_le_mul_left _ D
    calc
      _ = (u-t)*E-(mid-u)*(cap X u-cap X t) := by rw [←S]; ring
      _ ≤ _ := C

#print axioms two_cutoff_envelope
end
end OrderValue
