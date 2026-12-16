import MathProofs.OrderValueEnvelopeBasics
import MathProofs.OrderValueBoxCombined

namespace OrderValue
noncomputable section

theorem single_law_rows {n : ℕ} (X : Law n)
    (t U level loMean w z space gap rat k q : ℝ)
    (htu : t ≤ U) (hU : 0≤U) (heqLevel : level=U)
    (hw : 0≤w) (hz : 0≤z) (hwm : w≤loMean) (hzm : z≤loMean)
    (hq : 0≤q) (h1 : q≤1) (hqr : q≤rat) (hqg : gap*q≤space)
    (hk : 0≤k) (hk1 : k≤1) (hs : cutoffSlope X t U=k*q) :
    let l := level+loMean-max w z
    let h := level+loMean-min w z
    let m := (l+h)/2
    ∃ r : ℝ, OrderValueBox.RowHyp (mu X) (cap X U) level loMean w z
      space gap rat k q r (tentMean X l h) (stop X m) := by
  intro l h m
  have hlevel : U≤level := heqLevel.ge
  have hl : U≤l := by
    dsimp [l]
    linarith only [hlevel, max_le hwm hzm]
  have hlh : l≤h := by
    dsimp [l,h]
    linarith only [(min_le_left w z).trans (le_max_left w z)]
  have hd : h-l=|w-z| := by
    dsimp [l,h]
    rcases le_total w z with H|H
    · rw [min_eq_left H,max_eq_right H,abs_of_nonpos (sub_nonpos.mpr H)]; ring
    · rw [min_eq_right H,max_eq_left H,abs_of_nonneg (sub_nonneg.mpr H)]; ring
  have hδ : 0≤loMean-(w+z)*(1/2) := by linarith only [hwm,hzm]
  have hm : m=level+max 0 (loMean-(w+z)*(1/2)) := by
    dsimp [m,l,h]
    rw [max_eq_right hδ]
    linarith only [min_add_max w z]
  have H := uniform_cutoff_envelope X t U l h htu hU hl hlh
  dsimp only at H
  rw [hs] at H
  have hE : 0≤mu X-cap X U := sub_nonneg.mpr (cap_bounds X U hU).2.1
  have Hwidth : |w-z|≤loMean := abs_le.mpr ⟨by linarith only [hw,hzm],
    by linarith only [hz,hwm]⟩
  let r := if h=l then 0 else tentMean X l h/(h-l)
  have hJ0 := tentMean_nonneg X l h
  have hrd : tentMean X l h = (h-l)*r := by
    dsimp only [r]
    split_ifs with eq
    · have T : tentMean X l h ≤ 0 := by simpa [eq] using tent_le_width X l h hlh
      rw [le_antisymm T hJ0, mul_zero]
    · rw [mul_comm,div_mul_cancel₀ _ (sub_ne_zero.mpr eq)]
  have hr : 0≤r := by
    dsimp only [r]
    split_ifs
    · exact le_rfl
    · exact div_nonneg hJ0 (sub_nonneg.mpr hlh)
  have hrs : r≤k*q := by
    by_cases eq : h=l
    · simpa only [r,if_pos eq] using mul_nonneg hk hq
    · have hp := sub_pos.mpr (lt_of_le_of_ne hlh (Ne.symm eq))
      exact (le_of_mul_le_mul_left (by rw [←hrd]; exact H.1) hp)
  have hlimit : max 0 (loMean-(w+z)*(1/2))*r≤mu X-cap X U := by
    by_cases eq : h=l
    · simpa [r,eq] using hE
    · have hp := sub_pos.mpr (lt_of_le_of_ne hlh (Ne.symm eq))
      have T := H.2.1
      change (m-U)*tentMean X l h≤(h-l)*(mu X-cap X U) at T
      rw [hrd] at T
      have step : max 0 (loMean-(w+z)*(1/2))≤m-U := by rw [hm]; linarith only [hlevel]
      have A := mul_le_mul_of_nonneg_right step hr
      exact A.trans (le_of_mul_le_mul_left (by nlinarith only [T]) hp)
  refine ⟨r, ⟨hq,h1,hqr,hqg,hk,hk1,hr,hrs,Hwidth,by simpa only [hd] using hrd,
      by simpa only [max_eq_right hE] using hlimit, ?_,stop_ge_mu X m⟩⟩
  have T := H.2.2
  change m+max 0 (mu X-cap X U-(m-U)*(k*q))≤stop X m at T
  have DD : level=U := heqLevel
  rw [hm,DD] at T
  rw [hm]
  simpa only [DD,max_eq_right hE, add_sub_cancel_left] using T

#print axioms single_law_rows
end
end OrderValue
