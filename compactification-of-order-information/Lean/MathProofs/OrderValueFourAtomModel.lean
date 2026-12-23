import MathProofs.OrderValueEnvelopeSharp
import MathProofs.OrderValueTreeBridge

namespace OrderValue
noncomputable section

def pairLo {n m : ℕ} (X : Law n) (Y : Law m) := min (after X Y) (after Y X)
def pairHi {n m : ℕ} (X : Law n) (Y : Law m) := max (after X Y) (after Y X)

lemma pairLo_ge {n m : ℕ} (X : Law n) (Y : Law m) :
    max (mu X) (mu Y)≤pairLo X Y :=
  le_min (max_le (stop_ge_mu X _) (stop_ge_level X _))
    (max_le (stop_ge_level Y _) (stop_ge_mu Y _))

lemma pairLo_le_Hi {n m : ℕ} (X : Law n) (Y : Law m) : pairLo X Y≤pairHi X Y :=
  (min_le_left _ _).trans (le_max_left _ _)

lemma avg_pair_mid {n m : ℕ} (X : Law n) (Y : Law m) :
    averageAfter X Y=(pairLo X Y+pairHi X Y)/2 := by
  unfold averageAfter pairLo pairHi
  rw [min_add_max]

lemma two_caps {n k : ℕ} (A : Law n) (X : Law k) (a b : ℝ)
    (hmin : cap A (min a b)=cap X (min a b))
    (hmax : cap A (max a b)=cap X (max a b)) :
    cap A a=cap X a ∧ cap A b=cap X b := by
  rcases le_total a b with H | H
  · exact ⟨by simpa [min_eq_left H] using hmin,by simpa [max_eq_right H] using hmax⟩
  · exact ⟨by simpa [max_eq_left H] using hmax,by simpa [min_eq_right H] using hmin⟩

lemma after_replaced {n m k j : ℕ} (A : Law n) (B : Law m) (X : Law k) (Y : Law j)
    (hA : mu A=mu X) (hB : mu B=mu Y)
    (h : cap A (mu Y)=cap X (mu Y)) :
    after A B=after X Y := by
  rw [after_caps,after_caps,hA,hB,h]

theorem three_four_atom_dominance {n m k : ℕ} (X : Law n) (Y : Law m) (Z : Law k)
    (η : ℝ) (hη : 0<η) :
    ∃ A B C : Law 4, mu A=mu X ∧ mu B=mu Y ∧ mu C=mu Z ∧
      H3 A B C≤H3 X Y Z ∧ (R3 X Y Z-H3 X Y Z)-η<R3 A B C-H3 A B C := by
  have hmin {i j : ℕ} (F : Law i) (G : Law j) : 0≤min (mu F) (mu G) :=
    le_min (mu_nonneg F) (mu_nonneg G)
  have hm (a b : ℝ) : min a b≤max a b := (min_le_left _ _).trans (le_max_left _ _)
  rcases four_atom_dominates X _ _ (pairLo Y Z) (pairHi Y Z) η
      (hmin Y Z) (hm _ _) (pairLo_ge Y Z) (pairLo_le_Hi Y Z) hη
    with ⟨A,At,Au,Aμ,AH,AJ⟩
  rcases four_atom_dominates Y _ _ (pairLo X Z) (pairHi X Z) η
      (hmin X Z) (hm _ _) (pairLo_ge X Z) (pairLo_le_Hi X Z) hη
    with ⟨B,Bt,Bu,Bμ,BH,BJ⟩
  rcases four_atom_dominates Z _ _ (pairLo X Y) (pairHi X Y) η
      (hmin X Y) (hm _ _) (pairLo_ge X Y) (pairLo_le_Hi X Y) hη
    with ⟨C,Ct,Cu,Cμ,CH,CJ⟩
  have Xr := two_caps A X _ _ At Au
  have Yr := two_caps B Y _ _ Bt Bu
  have Zr := two_caps C Z _ _ Ct Cu
  have XY := after_replaced A B X Y Aμ Bμ Xr.1
  have XZ := after_replaced A C X Z Aμ Cμ Xr.2
  have YX := after_replaced B A Y X Bμ Aμ Yr.1
  have YZ := after_replaced B C Y Z Bμ Cμ Yr.2
  have ZX := after_replaced C A Z X Cμ Aμ Zr.1
  have ZY := after_replaced C B Z Y Cμ Bμ Zr.2
  have ML {a b c d : ℕ} (F : Law a) (G : Law b) (U : Law c) (V : Law d)
      (h₁ : after F G=after U V) (h₂ : after G F=after V U) :
      pairLo F G=pairLo U V ∧ pairHi F G=pairHi U V := by
    simp [pairLo,pairHi,h₁,h₂]
  have T₁ := ML B C Y Z YZ ZY
  have T₂ := ML A C X Z XZ ZX
  have T₃ := ML A B X Y XY YX
  have H := h3_stops X Y Z
  have H' := h3_stops A B C
  simp only [avg_pair_mid,T₁.1,T₁.2,T₂.1,T₂.2,T₃.1,T₃.2] at H H'
  have J := r3_gap_tents X Y Z
  have J' := r3_gap_tents A B C
  change 12*(R3 X Y Z-H3 X Y Z) = tentMean X (pairLo Y Z) (pairHi Y Z)+
    tentMean Y (pairLo X Z) (pairHi X Z)+tentMean Z (pairLo X Y) (pairHi X Y) at J
  change 12*(R3 A B C-H3 A B C) = tentMean A (pairLo B C) (pairHi B C)+
    tentMean B (pairLo A C) (pairHi A C)+tentMean C (pairLo A B) (pairHi A B) at J'
  rw [T₁.1,T₁.2,T₂.1,T₂.2,T₃.1,T₃.2] at J'
  exact ⟨A,B,C,Aμ,Bμ,Cμ,by linarith only [H,H',AH,BH,CH],by
    linarith only [AJ,BJ,CJ,J,J',hη]⟩

/-- To prove any factor in [0,1], it suffices to check the finite-policy game
    on four-point laws. A strict violation can be approximated there. -/
theorem four_atom_policy_iff (q : ℝ) (hq0 : 0≤q) (hq1 : q≤1) :
    (∀ (n m k : ℕ) (X : Law n) (Y : Law m) (Z : Law k),
      q*value (revealedThreeTree X Y Z) ≤ value (hiddenThreeTree X Y Z)) ↔
    (∀ X Y Z : Law 4, q*value (revealedThreeTree X Y Z) ≤ value (hiddenThreeTree X Y Z)) := by
  constructor
  · intro H X Y Z
    exact H 4 4 4 X Y Z
  · intro h n m k X Y Z
    rw [revealedThree_value,hiddenThree_value]
    by_contra! bad
    let η := (q*R3 X Y Z-H3 X Y Z)/2
    have hp : 0<η := by dsimp [η]; linarith only [bad]
    rcases three_four_atom_dominance X Y Z η hp with ⟨A,B,C,_,_,_,HH,JJ⟩
    have K := h A B C
    rw [revealedThree_value,hiddenThree_value] at K
    have U := mul_le_mul_of_nonneg_left HH (sub_nonneg.mpr hq1)
    have V := mul_le_mul_of_nonneg_left JJ.le hq0
    have Q := mul_le_mul_of_nonneg_right hq1 hp.le
    dsimp [η] at hp Q V
    nlinarith only [K,U,V,Q,hp]

#print axioms three_four_atom_dominance
#print axioms four_atom_policy_iff
end
end OrderValue
