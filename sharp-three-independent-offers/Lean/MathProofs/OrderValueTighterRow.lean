import MathProofs.OrderValueDeficitRatio
namespace OrderValueDyadic
open OrderValueBox

def factoredH (μ cap lvl mean w z space gap rat k : IB) : ℤ :=
  let c := cappedRatioHigh space.hi gap.lo
  let U := (mul k (minBox rat ⟨c,c⟩)).hi
  let delta := maxZero (add mean (neg (mul (add w z) ⟨S/2,S/2⟩)))
  let E := maxZero (add μ (neg cap))
  lvl.lo + E.lo + delta.lo * max 0 (S-U) / S

def tighterRow (μ cap lvl mean w z space gap rat k : IB) : ℤ × ℤ :=
  let old := upperRow μ cap lvl mean w z space gap rat k
  (min old.1 (tighterJ μ cap mean w z),
   max old.2 (factoredH μ cap lvl mean w z space gap rat k))

theorem tighterRow_sound
    {bμ bcap blvl bmean bw bz bspace bgap brat bk : IB}
    {μ cap lvl loMean w z space gap rat k q r J H : ℝ}
    (tμ : DH bμ μ) (tc : DH bcap cap) (tl : DH blvl lvl)
    (tm : DH bmean loMean) (tw : DH bw w) (tz : DH bz z)
    (te : DH bspace space) (tg : DH bgap gap)
    (tt : DH brat rat) (tk : DH bk k)
    (hw : w ≤ loMean) (hz : z ≤ loMean)
    (R : RowHyp μ cap lvl loMean w z space gap rat k q r J H) :
    let out := tighterRow bμ bcap blvl bmean bw bz bspace bgap brat bk
    J ≤ (scaled out.1 : ℝ) ∧ (scaled out.2 : ℝ) ≤ H := by
  have old := row_sound tμ tc tl tm tw tz te tg tt tk R
  let cr := cappedRatioHigh bspace.hi bgap.lo
  let U := (mul bk (minBox brat ⟨cr,cr⟩)).hi
  have Q := ratio_sound te.2 tg.1 R.q0 R.q1 R.qg
  have kk : DH (minBox brat ⟨cr,cr⟩) (min rat (scaled cr : ℝ)) :=
    min_sound tt ⟨le_rfl, le_rfl⟩
  have s_le : k*q ≤ (scaled U : ℝ) :=
    (mul_le_mul_of_nonneg_left (le_min R.qr Q) R.k0).trans (mul_sound tk kk).2
  have s_one : k*q ≤ 1 := mul_le_one₀ R.k1 R.q0 R.q1
  let delta := maxZero (add bmean (neg (mul (add bw bz) ⟨S/2,S/2⟩)))
  let exc := maxZero (add bμ (neg bcap))
  let t := max 0 (loMean-(w+z)*(1/2))
  have T : DH delta t := by
    have hf : DH ⟨S/2,S/2⟩ (1/2:ℝ) := by norm_num [DH,Holds,realBox]
    simpa only [t,delta,sub_eq_add_neg] using
      maxZero_sound (add_sound tm (neg_sound (mul_sound (add_sound tw tz) hf)))
  have E : DH exc (max 0 (μ-cap)) := by
    simpa only [exc,sub_eq_add_neg] using maxZero_sound (add_sound tμ (neg_sound tc))
  have nonneg : (0:ℝ) ≤ (scaled delta.lo : ℝ) := by
    exact_mod_cast (show (0:ℚ) ≤ scaled delta.lo by
      simpa only [scaled_zero] using scaled_mono (le_max_left 0 _ : 0 ≤ delta.lo))
  have h := stop_factored_lower nonneg T.1 tl.1 E.1 s_le s_one R.stop
  have hS : (scaled S : ℝ) = 1 := by norm_num [scaled,S]
  have f : (scaled (factoredH bμ bcap blvl bmean bw bz bspace bgap brat bk) : ℝ) ≤ H := by
    change (scaled (blvl.lo + exc.lo + delta.lo * max 0 (S-U) / S) : ℝ) ≤ H
    simp only [scaled_add,Rat.cast_add]
    have p : (scaled (delta.lo * max 0 (S-U) / S) : ℝ) ≤
        (scaled delta.lo : ℝ) * (scaled (max 0 (S-U)) : ℝ) := by
      exact_mod_cast floor_scaled delta.lo (max 0 (S-U))
    simp only [scaled_max, Int.sub_eq_add_neg, scaled_add, scaled_neg,
      scaled_zero, Rat.cast_max, Rat.cast_add, Rat.cast_neg, Rat.cast_zero, hS] at p
    rw [← sub_eq_add_neg] at p
    exact (add_le_add_left p _).trans h
  simp only [tighterRow,scaled_min,scaled_max,Rat.cast_min,Rat.cast_max]
  exact ⟨le_min old.1 (tighterJ_sound tμ tc tm tw tz hw hz R), max_le old.2 f⟩

#print axioms tighterRow_sound
end OrderValueDyadic
