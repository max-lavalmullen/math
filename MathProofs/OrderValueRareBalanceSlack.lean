import MathProofs.OrderValueShoulderMixture
namespace OrderValue
noncomputable section

/-- Weight put on the midpoint-sensitive constraint by the affine envelope. -/
def balanceWeight (p : ℝ) : ℝ :=
  (optRetain*(1-p)+2*(1-optRetain)*(6+p)/4) /
    (optRetain*((1+p)/2+(1-p)))

lemma optRetain_ge_nineteen_twentieths : (19/20:ℝ)≤optRetain := by
  unfold optRetain
  have S : (10:ℝ)≤Real.sqrt 102 := by
    nlinarith only [sqrt102_sq,Real.sqrt_nonneg (102:ℝ)]
  linarith only [S]

lemma peak_base_balance_slack {a p D u : ℝ} (p0 : 0≤p) (p1 : p≤1)
    (hD1 : D≤a*(1+p)/2-u/2) (hD2 : D≤(1-p)*(1-a)) :
    optRetain*D + balanceWeight p*optRetain*u/2 ≤
      2*(1-optRetain)*peakBase a p := by
  let A := balancedMean p
  let ρ := optRetain
  let k := 2*(1-ρ)
  let M := (1+p)/2
  let N := 1-p
  let C := (6+p)/4
  let U := ρ*M-k*C
  let V := ρ*N+k*C
  let lam := balanceWeight p
  have r0 : 0≤ρ := opt_retention_bounds.1
  have r1 : ρ≤1 := opt_retention_bounds.2
  have r19 : 19/20≤ρ := optRetain_ge_nineteen_twentieths
  have k0 : 0≤k := by dsimp [k]; linarith only [r1]
  have k1 : k≤1/10 := by dsimp [k]; linarith only [r19]
  have M0 : 1/2≤M := by dsimp [M]; linarith only [p0]
  have N0 : 0≤N := by dsimp [N]; linarith only [p1]
  have C0 : 0≤C := by dsimp [C]; linarith only [p0]
  have C1 : C≤7/4 := by dsimp [C]; linarith only [p1]
  have U0 : 0≤U := by
    have t := mul_le_mul_of_nonneg_left M0 r0
    have j := mul_le_mul_of_nonneg_left C1 k0
    dsimp [U] at *
    linarith only [t,j,r19,k1]
  have V0 : 0≤V := add_nonneg (mul_nonneg r0 N0) (mul_nonneg k0 C0)
  have P : U+V=ρ*(M+N) := by dsimp [U,V]; ring
  have P0 : 0<ρ*(M+N) := mul_pos (by linarith only [r19]) (by linarith only [M0,N0])
  have lameq : lam=V/(ρ*(M+N)) := by unfold lam balanceWeight V ρ k M N C; ring
  have lam0 : 0≤lam := by rw [lameq]; exact div_nonneg V0 P0.le
  have lam1 : lam≤1 := by rw [lameq]; exact (div_le_iff₀ P0).2 (by linarith only [U0,P])
  have lamP : lam*(U+V)=V := by rw [P,lameq,div_mul_cancel₀ _ P0.ne']
  obtain ⟨A0,A1,bal⟩ := balancedMean_extended p p0 p1
  change (1-p)*A+p*(1+A/2)=1-A/2 at bal
  have eq : A*M=N*(1-A) := by dsimp [M,N]; linarith only [bal]
  have E : A*M=A*(1+p)/2 := by dsimp [M]; ring
  have L := peak_base_envelope A0 p0 p1 (D:=A*M)
      E.le (by simpa only [N] using eq.le)
  change ρ*(A*M)≤k*peakBase A p at L
  have l1 := mul_le_mul_of_nonneg_left hD1 r0
  have l2 := mul_le_mul_of_nonneg_left hD2 r0
  have E1 : ρ*D+ρ*u/2-k*peakBase a p≤U*(a-A) := by
    have E : peakBase a p=peakBase A p+C*(a-A) := by dsimp [peakBase,C]; ring
    rw [E]
    dsimp [U]
    dsimp [M]
    dsimp [M] at L
    nlinarith only [l1,L]
  have E2 : ρ*D-k*peakBase a p≤ -V*(a-A) := by
    have E : peakBase a p=peakBase A p+C*(a-A) := by dsimp [peakBase,C]; ring
    have L' : ρ*(N*(1-A))≤k*peakBase A p := by rw [←eq]; exact L
    rw [E]
    dsimp [V,N]
    dsimp [N] at L'
    nlinarith only [l2,L']
  have W1 := mul_le_mul_of_nonneg_left E1 lam0
  have W2 := mul_le_mul_of_nonneg_left E2 (sub_nonneg.mpr lam1)
  have cancel : lam*(U*(a-A))+(1-lam)*(-V*(a-A))=0 := by
    calc
      _ = (lam*(U+V)-V)*(a-A) := by ring
      _ = 0 := by rw [lamP,sub_self,zero_mul]
  change ρ*D+lam*ρ*u/2≤k*peakBase a p
  nlinarith only [W1,W2,cancel]

#print axioms peak_base_balance_slack
end
end OrderValue
