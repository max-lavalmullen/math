import MathProofs.OrderValueRareFiniteEnvelope

namespace OrderValue
noncomputable section

/-- Simultaneous tightness of the left and right deficit envelopes
forces all three moment inequalities to be tight. -/
lemma finite_peak_moments_eq {a p q b w f d D e : ℝ}
    (a1 : a<1) (e1 : e<1)
    (pq : p≤q) (df : d≤f) (de : d=p*(a-e)/2)
    (wb : b≤w) (wf : (1-q)*a+q+f≤w)
    (DD : D=d+min (a+(1-e)*b-1) (1-w))
    (DL : D=finitePeakLeft a p e) (DR : D=finitePeakRight a p) :
    b=w ∧ w=finiteShoulderFloor a p e ∧ q=p ∧ f=d := by
  let s := finiteShoulderFloor a p e
  have Q := mul_le_mul_of_nonneg_right pq (sub_nonneg.mpr a1.le)
  have Slo : s≤w := by
    dsimp [s,finiteShoulderFloor]
    nlinarith only [Q,df,de,wf]
  have D2 := min_le_right (a+(1-e)*b-1) (1-w)
  have Shi : w≤s := by
    dsimp [s,finiteShoulderFloor]
    unfold finitePeakRight at DR
    nlinarith only [DR,DD,de,D2]
  have ws : w=s := le_antisymm Shi Slo
  have W : (q-p)*(1-a)+(f-d)≤0 := by
    dsimp [s,finiteShoulderFloor] at ws
    nlinarith only [ws,de,wf]
  have Q0 := mul_nonneg (sub_nonneg.mpr pq) (sub_nonneg.mpr a1.le)
  have fe : f=d := by linarith only [W,Q0,df]
  have qe : q=p := by
    by_contra h
    have M := mul_pos (lt_of_le_of_ne pq (Ne.symm h) |> sub_pos.mpr) (sub_pos.mpr a1)
    linarith only [W,M,fe]
  have D1 := min_le_left (a+(1-e)*b-1) (1-w)
  have DV : 0≤(1-e)*(b-w) := by
    unfold finitePeakLeft at DL
    change D=p*(a-e)/2+(a-e*s)/2 at DL
    rw [← ws] at DL
    nlinarith only [D1,D2,DL,DD,de]
  have B : w≤b := sub_nonneg.mp ((mul_nonneg_iff_of_pos_left (sub_pos.mpr e1)).mp DV)
  exact ⟨le_antisymm wb B,ws,qe,fe⟩

#print axioms finite_peak_moments_eq
end
end OrderValue
