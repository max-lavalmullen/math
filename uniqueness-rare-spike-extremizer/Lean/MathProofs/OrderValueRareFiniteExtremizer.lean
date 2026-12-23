import MathProofs.OrderValueRareFiniteEqualityLocalize

namespace OrderValue
open Set
noncomputable section

/-- Every finite law attaining the sharp small-positive-spike
guarantee has the specified support, mean and mixing probability. -/
theorem rare_finite_extremizer_unique :
    ∃ ε : ℝ, 0<ε ∧ ∀ {e : ℝ} (e0 : 0<e) (ee : e≤ε),
      ∃ q∈shiftInterval, shiftCritical q e=0 ∧
        IsMinOn (fun p => shiftCurve p e) shiftInterval q ∧
        ∀ {n : ℕ} (Y : Law n) (by1 : mu Y≤1) {a : ℝ} (a0 : 0≤a) (a1 : a≤1)
          (ec : e≤1),
          let X := rare a e a0 e0 ec
          shiftCurve q e * rF (stop X) (stop Y) (fun t=>max 1 t) =
            hF (stop X) (stop Y) (fun t=>max 1 t) →
          a=shiftMean q e ∧
          (∀ i, 0<Y.p i → Y.x i=a ∨ Y.x i=1+(a-e)/2) ∧
          (∑ i, if Y.x i=1+(a-e)/2 then Y.p i else 0)=q := by
  obtain ⟨δ,d0,loc⟩ := rare_finite_equality_localizes
  refine ⟨min δ (1/100),lt_min d0 (by norm_num),?_⟩
  intro e e0 ee
  have sm : e≤1/100 := ee.trans (min_le_right _ _)
  obtain ⟨q,mq,rt,strict⟩ := shift_curve_unique e0.le sm
  have mn : IsMinOn (fun p => shiftCurve p e) shiftInterval q := by
    apply isMinOn_iff.mpr
    intro z hz
    by_cases eq : z=q
    · rw [eq]
    · exact (strict z hz eq).le
  have up := (isMinOn_iff.mp mn optQ optQ_mem_shiftInterval).trans
    (shift_curve_optQ_upper e0.le sm)
  refine ⟨q,mq,rt,mn,?_⟩
  intro n Y b1 a a0 a1 ec X eq
  dsimp [X] at eq
  obtain ⟨hs,w,x,pp,R0⟩ := loc Y b1 a0 a1 e0 ec (ee.trans (min_le_left _ _)) up eq
  have r := (div_eq_iff R0.ne').mpr eq.symm
  let p := finiteSpikeTentWeight Y a e
  have L := rare_finite_local_optimal Y a0 a1 e0 sm hs b1 w x pp.1 pp.2 R0
  change shiftCurve p e≤_ at L
  rw [r] at L
  have pq : p=q := by
    by_contra h
    exact (not_lt_of_ge L) (strict p pp h)
  have rx := r
  rw [←pq] at rx
  have H := rare_finite_local_equality Y a0 a1 e0 sm hs b1 w x pp R0 rx
  have pEq : finiteSpikeTentWeight Y a e=q := pq
  simpa only [pEq] using H

#print axioms rare_finite_extremizer_unique
end
end OrderValue
