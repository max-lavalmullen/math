import MathProofs.DecisionStoppingErasedComplete
namespace DecisionStoppingErasedAdvice
open Finset DecisionStoppingAdvice
noncomputable section

theorem erased_exact_gain_bound (r p : ℝ) (R : 1≤r) (P : 0≤p) (PU : p≤1)
    {n m : ℕ} (MN : m≤n) {g : ℝ} (EX : ErasedExact r p n m g) :
    g≤lowGain r p m (n+1-m) ∧
      ∀ d≤n-m,g≤weightedGain r p (m+1) (n+1-d) d := by
  obtain ⟨U,I,π,E,B,D,F,K⟩:=EX.2
  letI:=I
  obtain ⟨PN,PS,EN,ES,BN,BS,DN,DS⟩:=F
  constructor
  · obtain ⟨k,hk⟩:=noisy_low_dual r p R P PU MN π E B D PN PS EN ES BN BS DN DS
    have V:=K k
    linarith only [hk,V]
  · intro d hd
    obtain ⟨k,hk⟩:=noisy_weighted_dual r p R P PU MN hd π E B D PN PS EN ES BN BS DN DS
    have V:=K k
    linarith only [hk,V]

theorem erased_exact_unique (r p : ℝ) (n m : ℕ) (g h : ℝ)
    (EX : ErasedExact r p n m g) (EY : ErasedExact r p n m h) : g=h := by
  obtain ⟨U,I,π,E,B,D,F,K⟩:=EX.2
  letI:=I
  obtain ⟨k,hk⟩:=EY.1 U π E B D F
  have V:=K k
  obtain ⟨U',I',π',E',B',D',F',K'⟩:=EY.2
  letI:=I'
  obtain ⟨l,hl⟩:=EX.1 U' π' E' B' D' F'
  have W:=K' l
  linarith only [hk,V,hl,W]

theorem erased_envelope (r p : ℝ) (R : 1≤r) (P : 0≤p) (PU : p≤1)
    (n m : ℕ) (M : 0 < m) (MN : m < n) :
    ∃ g, ErasedExact r p n m g ∧
      g≤lowGain r p m (n+1-m) ∧
      (∀ d≤n-m,g≤weightedGain r p (m+1) (n+1-d) d) ∧
      (g=lowGain r p m (n+1-m) ∨ ∃ d≤n-m,g=weightedGain r p (m+1) (n+1-d) d) := by
  obtain ⟨L,H⟩:=erased_interior_all_p r p R P PU n m M MN
  by_cases h : p*geoPrefix r (n+1-m)≤1
  · have EX:=L h
    obtain ⟨A,B⟩:=erased_exact_gain_bound r p R P PU MN.le EX
    exact ⟨_,EX,A,B,Or.inl rfl⟩
  · obtain ⟨d,HD,EX,_⟩:=H (le_of_lt (lt_of_not_ge h))
    obtain ⟨A,B⟩:=erased_exact_gain_bound r p R P PU MN.le EX
    exact ⟨_,EX,A,B,Or.inr ⟨d,HD,rfl⟩⟩

theorem lowGain_affine (r p q t : ℝ) (m L : ℕ) :
    lowGain r (t*p+(1-t)*q) m L=t*lowGain r p m L+(1-t)*lowGain r q m L := by
  unfold lowGain
  simp only [div_eq_mul_inv]
  ring

theorem weightedGain_affine (r p q t : ℝ) (M N d : ℕ) :
    weightedGain r (t*p+(1-t)*q) M N d=t*weightedGain r p M N d+(1-t)*weightedGain r q M N d := by
  unfold weightedGain
  simp only [div_eq_mul_inv]
  ring

theorem erased_gain_concave (r p q t g h v : ℝ) (R : 1≤r)
    (P : 0≤p) (PU : p≤1) (Q : 0≤q) (QU : q≤1) (T : 0≤t) (TU : t≤1)
    (n m : ℕ) (M : 0 < m) (MN : m < n)
    (EX : ErasedExact r p n m g) (EY : ErasedExact r q n m h)
    (EZ : ErasedExact r (t*p+(1-t)*q) n m v) :
    t*g+(1-t)*h≤v := by
  have L : 0≤t*p+(1-t)*q:=add_nonneg (mul_nonneg T P) (mul_nonneg (by linarith) Q)
  have U : t*p+(1-t)*q≤1:=by nlinarith [mul_nonneg T (sub_nonneg.mpr PU),mul_nonneg (sub_nonneg.mpr TU) (sub_nonneg.mpr QU)]
  obtain ⟨w,EW,_,_,K⟩:=erased_envelope r (t*p+(1-t)*q) R L U n m M MN
  have J:=erased_exact_unique r _ n m _ _ EZ EW
  rw [J]
  obtain ⟨X1,X2⟩:=erased_exact_gain_bound r p R P PU MN.le EX
  obtain ⟨Y1,Y2⟩:=erased_exact_gain_bound r q R Q QU MN.le EY
  rcases K with K|⟨d,hd,K⟩
  · rw [K,lowGain_affine]
    exact add_le_add (mul_le_mul_of_nonneg_left X1 T) (mul_le_mul_of_nonneg_left Y1 (by linarith))
  · rw [K,weightedGain_affine]
    exact add_le_add (mul_le_mul_of_nonneg_left (X2 d hd) T) (mul_le_mul_of_nonneg_left (Y2 d hd) (by linarith))

#print axioms erased_exact_gain_bound
#print axioms erased_exact_unique
#print axioms erased_envelope
#print axioms lowGain_affine
#print axioms weightedGain_affine
#print axioms erased_gain_concave
end
end DecisionStoppingErasedAdvice
