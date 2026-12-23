import MathProofs.OrderValueFourAtomModel

namespace OrderValue
noncomputable section

def rowStop {n : ℕ} (X : Law n) (t u l h : ℝ) :=
  let m := (l+h)/2
  m+max 0 ((mu X-cap X u)-cutoffSlope X t u*(m-u))

def rowTent {n : ℕ} (X : Law n) (t u l h : ℝ) :=
  let δ := (l+h)/2-u
  (h-l)*(if δ=0 then cutoffSlope X t u else min (cutoffSlope X t u) ((mu X-cap X u)/δ))

def frozenRow {n m k : ℕ} (_X : Law n) (Y : Law m) (Z : Law k)
    (q : (ℝ → ℝ → ℝ → ℝ → ℝ)) :=
  q (min (mu Y) (mu Z)) (max (mu Y) (mu Z)) (pairLo Y Z) (pairHi Y Z)

def frozenH {n m k : ℕ} (X : Law n) (Y : Law m) (Z : Law k) :=
  (frozenRow X Y Z (rowStop X)+frozenRow Y X Z (rowStop Y)+frozenRow Z X Y (rowStop Z))/3

def frozenJ {n m k : ℕ} (X : Law n) (Y : Law m) (Z : Law k) :=
  frozenRow X Y Z (rowTent X)+frozenRow Y X Z (rowTent Y)+frozenRow Z X Y (rowTent Z)

lemma row_certificate {n : ℕ} (X : Law n) (t u l h : ℝ)
    (ht : 0≤t) (htu : t≤u) (hul : u≤l) (hlh : l≤h) :
    rowStop X t u l h≤stop X ((l+h)/2) ∧ tentMean X l h≤rowTent X t u l h := by
  let m := (l+h)/2
  let δ := m-u
  let s := cutoffSlope X t u
  let E := mu X-cap X u
  have H := uniform_cutoff_envelope X t u l h htu (ht.trans htu) hul hlh
  change tentMean X l h≤(h-l)*s ∧ δ*tentMean X l h≤(h-l)*E ∧
    m+max 0 (E-δ*s)≤stop X m at H
  constructor
  · change m+max 0 (E-s*δ)≤stop X m
    rw [mul_comm s δ]
    exact H.2.2
  · change tentMean X l h≤(h-l)*(if δ=0 then s else min s (E/δ))
    split_ifs with h0
    · exact H.1
    · have δ0 : 0<δ := lt_of_le_of_ne (by dsimp [δ,m]; linarith only [hul,hlh]) (Ne.symm h0)
      rw [mul_min_of_nonneg _ _ (sub_nonneg.mpr hlh)]
      refine le_min H.1 ?_
      rw [←mul_div_assoc]
      apply (le_div_iff₀ δ0).mpr
      rw [mul_comm]
      exact H.2.1

lemma row_certificate_pair {n m k : ℕ} (X : Law n) (Y : Law m) (Z : Law k) :
    frozenRow X Y Z (rowStop X)≤stop X (averageAfter Y Z) ∧
      tentMean X (pairLo Y Z) (pairHi Y Z)≤frozenRow X Y Z (rowTent X) := by
  rw [avg_pair_mid]
  unfold frozenRow
  exact row_certificate X _ _ _ _ (le_min (mu_nonneg Y) (mu_nonneg Z))
    ((min_le_left _ _).trans (le_max_left _ _)) (pairLo_ge Y Z) (pairLo_le_Hi Y Z)

theorem frozen_bound {n m k : ℕ} (X : Law n) (Y : Law m) (Z : Law k) :
    frozenH X Y Z≤H3 X Y Z ∧ 12*(R3 X Y Z-H3 X Y Z)≤frozenJ X Y Z := by
  have A := row_certificate_pair X Y Z
  have B := row_certificate_pair Y X Z
  have C := row_certificate_pair Z X Y
  have H := h3_stops X Y Z
  have J := r3_gap_tents X Y Z
  change 12*(R3 X Y Z-H3 X Y Z) = tentMean X (pairLo Y Z) (pairHi Y Z)+
    tentMean Y (pairLo X Z) (pairHi X Z)+tentMean Z (pairLo X Y) (pairHi X Y) at J
  constructor
  · unfold frozenH; linarith only [A.1,B.1,C.1,H]
  · unfold frozenJ; linarith only [A.2,B.2,C.2,J]

lemma row_approx_pair {n m k : ℕ} (X : Law n) (Y : Law m) (Z : Law k) (η : ℝ) (hη : 0<η) :
    ∃ A : Law 4, mu A=mu X ∧ cap A (mu Y)=cap X (mu Y) ∧ cap A (mu Z)=cap X (mu Z) ∧
      stop A (averageAfter Y Z)=frozenRow X Y Z (rowStop X) ∧
      frozenRow X Y Z (rowTent X)-η<tentMean A (pairLo Y Z) (pairHi Y Z) := by
  rcases envelope_four_atom_reduction X _ _ (pairLo Y Z) (pairHi Y Z) η
    (le_min (mu_nonneg Y) (mu_nonneg Z)) ((min_le_left _ _).trans (le_max_left _ _))
    (pairLo_ge Y Z) (pairLo_le_Hi Y Z) hη with ⟨A,At,Au,Aμ,AH,AJ⟩
  have S := two_caps A X _ _ At Au
  exact ⟨A,Aμ,S.1,S.2,by rw [avg_pair_mid]; exact AH,AJ⟩

theorem frozen_approached {n m k : ℕ} (X : Law n) (Y : Law m) (Z : Law k)
    (η : ℝ) (hη : 0<η) :
    ∃ A B C : Law 4, mu A=mu X ∧ mu B=mu Y ∧ mu C=mu Z ∧
      after A B=after X Y ∧ after A C=after X Z ∧
      after B A=after Y X ∧ after B C=after Y Z ∧
      after C A=after Z X ∧ after C B=after Z Y ∧
      H3 A B C=frozenH X Y Z ∧
        frozenJ X Y Z-η<12*(R3 A B C-H3 A B C) := by
  have rs : 0<η/3 := by linarith only [hη]
  rcases row_approx_pair X Y Z _ rs with ⟨A,Aμ,AcY,AcZ,AH,AJ⟩
  rcases row_approx_pair Y X Z _ rs with ⟨B,Bμ,BcX,BcZ,BH,BJ⟩
  rcases row_approx_pair Z X Y _ rs with ⟨C,Cμ,CcX,CcY,CH,CJ⟩
  have XY := after_replaced A B X Y Aμ Bμ AcY
  have XZ := after_replaced A C X Z Aμ Cμ AcZ
  have YX := after_replaced B A Y X Bμ Aμ BcX
  have YZ := after_replaced B C Y Z Bμ Cμ BcZ
  have ZX := after_replaced C A Z X Cμ Aμ CcX
  have ZY := after_replaced C B Z Y Cμ Bμ CcY
  have H' := h3_stops A B C
  simp only [averageAfter,XY,XZ,YX,YZ,ZX,ZY] at H' AH BH CH
  have J' := r3_gap_tents A B C
  simp only [XY,XZ,YX,YZ,ZX,ZY] at J'
  unfold pairLo pairHi at AJ BJ CJ
  refine ⟨A,B,C,Aμ,Bμ,Cμ,XY,XZ,YX,YZ,ZX,ZY,?_,?_⟩
  · unfold frozenH; linarith only [H',AH,BH,CH]
  · unfold frozenJ; linarith only [J',AJ,BJ,CJ]

#print axioms frozen_bound
#print axioms frozen_approached
end
end OrderValue
