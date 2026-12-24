import MathProofs.OrderValueCoincident

namespace OrderValue
noncomputable section

def cutoffSlope {n : ℕ} (X : Law n) (t u : ℝ) :=
  if t<u then (cap X u-cap X t)/(u-t) else if u=0 then 1 else cap X u/u

theorem cutoff_representation {n : ℕ} (X : Law n) (t u ρ : ℝ)
    (ht : 0≤t) (htu : t≤u) (hρ : 0≤ρ) (hρ1 : ρ≤1)
    (hr : cap X t=t*ρ) (hz : t=0 → ρ=1) :
    ∃ k q : ℝ, 0≤k ∧ k≤1 ∧ 0≤q ∧ q≤1 ∧ q≤ρ ∧
      (u-t)*q≤min (mu X) u-cap X t ∧ cutoffSlope X t u=k*q ∧
      cap X u=cap X t+k*min (min (min (mu X) u-cap X t) (u-t)) (ρ*(u-t)) := by
  let E := min (mu X) u-cap X t
  let Δ := u-t
  let inc := cap X u-cap X t
  have hE : 0≤E := sub_nonneg.mpr (le_min (cap_bounds X t ht).2.1 ((cap_bounds X t ht).2.2.trans htu))
  by_cases he : t=u
  · subst u
    refine ⟨1, ρ, by norm_num, le_rfl, hρ, hρ1, le_rfl, ?_, ?_, ?_⟩
    · simpa only [sub_self,zero_mul] using hE
    · simp only [cutoffSlope, lt_self_iff_false, if_false, one_mul]
      by_cases ht0 : t=0
      · simp [ht0, hz ht0]
      · rw [if_neg ht0, hr, mul_comm, mul_div_cancel_right₀ _ ht0]
    · rw [sub_self,mul_zero,min_eq_right hE,min_self,mul_zero,add_zero]
  · have hlt := lt_of_le_of_ne htu he
    have hd : 0<Δ := sub_pos.mpr hlt
    have hi : 0≤inc := sub_nonneg.mpr (cap_steps X t u htu).1
    have bound : inc≤min (min E Δ) (ρ*Δ) := by
      refine le_min (le_min ?_ (cap_steps X t u htu).2) ?_
      · exact sub_le_sub_right (le_min (cap_bounds X u (ht.trans htu)).2.1 (cap_bounds X u (ht.trans htu)).2.2) _
      by_cases tt : t=0
      · rw [hz tt,one_mul]
        exact (cap_steps X t u htu).2
      · have P := cap_divided_difference X 0 t u ht htu
        simp only [sub_zero, cap_at_zero] at P
        rw [hr] at P
        have hp := lt_of_le_of_ne ht (Ne.symm tt)
        apply le_of_mul_le_mul_left _ hp
        calc
          t*inc ≤ (u-t)*(t*ρ)  := by simpa only [inc, hr] using P
          _ = t*(ρ*Δ) := by dsimp [Δ]; ring
    let M := min (min E Δ) (ρ*Δ)
    have m0 : 0≤M := hi.trans bound
    have mE : M≤E := (min_le_left _ _).trans (min_le_left _ _)
    have md : M≤Δ := (min_le_left _ _).trans (min_le_right _ _)
    have mr : M≤ρ*Δ := min_le_right _ _
    let k := if M=0 then 0 else inc/M
    have K : k*M=inc := by
      dsimp only [k]
      split_ifs with hm
      · have z : inc=0 := le_antisymm (bound.trans (le_of_eq hm)) hi
        simp [z]
      · exact div_mul_cancel₀ _ hm
    have k0 : 0≤k := by dsimp [k]; split_ifs <;> positivity
    have k1 : k≤1 := by
      dsimp only [k]
      split_ifs with hm
      · norm_num
      · exact (div_le_one (lt_of_le_of_ne m0 (Ne.symm hm))).mpr bound
    refine ⟨k, M/Δ, k0, k1, div_nonneg m0 hd.le,
      (div_le_one hd).mpr md, (div_le_iff₀ hd).mpr mr, ?_, ?_, ?_⟩
    · rw [mul_comm,div_mul_cancel₀ _ hd.ne']; exact mE
    · simp only [cutoffSlope, if_pos hlt]
      change inc / Δ = k * (M/Δ)
      rw [←mul_div_assoc, K]
    · change cap X u = cap X t+k*M
      rw [K]
      dsimp [inc]
      ring

#print axioms cutoff_representation
end
end OrderValue
