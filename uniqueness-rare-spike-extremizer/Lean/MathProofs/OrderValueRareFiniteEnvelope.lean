import MathProofs.OrderValueRareShiftIdentity

namespace OrderValue
noncomputable section

/-- The smallest lower bound on the middle shoulder continuation
at fixed finite-spike tent weight. -/
def finiteShoulderFloor (a p e : ℝ) : ℝ := (1-p)*a+p+p*(a-e)/2

def finitePeakBase (a p e : ℝ) : ℝ :=
  a+(1-e)*(1+p*(a-e)/4)+(1+(a-e)/2)+1

def finitePeakLeft (a p e : ℝ) : ℝ :=
  p*(a-e)/2+(a-e*finiteShoulderFloor a p e)/2

def finitePeakRight (a p : ℝ) : ℝ := (1-p)*(1-a)

/-- The shifted balance is not just an example: it is the intersection
of the two upper bounds on the finite Jensen gap. -/
lemma finite_peak_bounds {a p q b w f d H D e : ℝ}
    (a1 : a≤1) (e0 : 0≤e) (e1 : e≤1)
    (pq : p≤q) (df : d≤f) (de : d=p*(a-e)/2)
    (wb : b≤w) (wf : (1-q)*a+q+f≤w)
    (HH : a+(1-e)*(1+f/2)+(1+(a-e)/2)+1≤3*H)
    (DD : D=d+min (a+(1-e)*b-1) (1-w)) :
    finitePeakBase a p e≤3*H ∧
    D≤finitePeakLeft a p e ∧ D≤finitePeakRight a p := by
  let s := finiteShoulderFloor a p e
  have wS : s≤w := by
    have M := mul_le_mul_of_nonneg_right pq (sub_nonneg.mpr a1)
    unfold s finiteShoulderFloor
    nlinarith only [df,de,wf,M]
  have Hf := mul_le_mul_of_nonneg_left df (show 0≤(1-e)/2 by linarith only [e1])
  rw [de] at Hf
  have D1 := min_le_left (a+(1-e)*b-1) (1-w)
  have D2 := min_le_right (a+(1-e)*b-1) (1-w)
  have Dw := mul_le_mul_of_nonneg_left wb (sub_nonneg.mpr e1)
  have De := mul_le_mul_of_nonneg_left wS e0
  refine ⟨?_,?_,?_⟩
  · unfold finitePeakBase
    nlinarith only [HH,Hf,de]
  · change D≤p*(a-e)/2+(a-e*s)/2
    change e*s≤e*w at De
    nlinarith only [DD,de,D1,D2,Dw,De]
  · unfold finitePeakRight
    dsimp only [s,finiteShoulderFloor] at wS
    nlinarith only [DD,de,D2,wS]

lemma finite_peak_intersection (p e : ℝ) (nz : shiftDiv p e≠0) :
    finitePeakLeft (shiftMean p e) p e=finitePeakRight (shiftMean p e) p := by
  obtain ⟨hb,hs⟩ := shifted_balance_plane p e nz
  have floor : finiteShoulderFloor (shiftMean p e) p e=shiftShoulderMean p e := by
    unfold finiteShoulderFloor shiftShoulderHigh at *
    linarith only [hs]
  unfold finitePeakLeft finitePeakRight
  rw [floor]
  unfold finiteShoulderFloor at floor
  nlinarith only [floor,hb]

#print axioms finite_peak_bounds
#print axioms finite_peak_intersection
end
end OrderValue
