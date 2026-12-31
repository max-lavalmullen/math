import MathProofs.DecisionStoppingErasedWeightedPlateau
namespace DecisionStoppingErasedAdvice
open Finset DecisionStoppingAdvice
noncomputable section

def lowGain (r p : ℝ) (m L : ℕ) := (1+p*r^L*geoPrefix r m)/(geoPrefix r (L+m))
def earlyEffective (r p : ℝ) (m L i : ℕ) := (lowGain r p m L-p)*r^i
def earlyTotal (r p : ℝ) (m L : ℕ) := (lowGain r p m L-p)*geoPrefix r m

theorem geoPrefix_add (r : ℝ) (L m : ℕ) : geoPrefix r (L+m)=geoPrefix r L+r^L*geoPrefix r m := by
  unfold geoPrefix
  rw [sum_range_add,mul_sum]
  congr 1
  apply sum_congr rfl;intro i _
  rw [pow_add]

theorem geoPrefix_le (r : ℝ) (R : 0 ≤ r) {L N : ℕ} (H : L ≤ N) :
    geoPrefix r L≤geoPrefix r N :=
  sum_le_sum_of_subset_of_nonneg (range_subset.mpr H) fun i _ _=>pow_nonneg R i

theorem low_gain_properties (r p : ℝ) (R : 1 ≤ r) (P : 0 ≤ p) (PU : p < 1) (m L : ℕ) (L0 : 0 < L)
    (H : p*geoPrefix r L≤1) :
    let g:=lowGain r p m L
    let A:=earlyTotal r p m L
    0 < g ∧ p ≤ g ∧ 0 ≤ A ∧ A ≤ 1-p ∧ A < 1 ∧
      r^L*A+g*geoPrefix r L=1 := by
  dsimp only
  have RP : 0 < r := by linarith
  have SL : 1 ≤ geoPrefix r L := by
    obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : L≠0)
    exact geoPrefix_succ_ge_one r RP.le j
  have SN : 0 < geoPrefix r (L+m) := by
    have := geoPrefix_le r RP.le (show L ≤ L+m by omega)
    linarith
  have SM : 0 ≤ geoPrefix r m := geoPrefix_nonneg r RP.le m
  have TP : 0 < lowGain r p m L := by unfold lowGain;exact div_pos (by positivity) SN
  have E : lowGain r p m L-p=(1-p*geoPrefix r L)/geoPrefix r (L+m) := by
    unfold lowGain;field_simp;rw [geoPrefix_add];ring
  have G : p ≤ lowGain r p m L := by rw [←sub_nonneg,E];exact div_nonneg (sub_nonneg.mpr H) SN.le
  have A : 0 ≤ earlyTotal r p m L := mul_nonneg (sub_nonneg.mpr G) SM
  have U : earlyTotal r p m L≤1-p := by
    unfold earlyTotal;rw [E]
    have V : (1-p*geoPrefix r L)/geoPrefix r (L+m) ≤ (1-p)/geoPrefix r (L+m) := by
      exact div_le_div_of_nonneg_right (by nlinarith [mul_nonneg P (sub_nonneg.mpr SL)]) SN.le
    calc
      _ ≤ ((1-p)/geoPrefix r (L+m))*geoPrefix r m := mul_le_mul_of_nonneg_right V SM
      _ ≤ ((1-p)/geoPrefix r (L+m))*geoPrefix r (L+m) := mul_le_mul_of_nonneg_left
        (geoPrefix_le r RP.le (show m ≤ L+m by omega)) (div_nonneg (by linarith) SN.le)
      _ = _ := by field_simp
  have T : r^L*earlyTotal r p m L+lowGain r p m L*geoPrefix r L=1 := by
    unfold earlyTotal lowGain;field_simp;rw [geoPrefix_add];ring
  have A1 : earlyTotal r p m L<1 := by
    by_contra! C
    have V : 1 ≤ r^L := one_le_pow₀ R
    have W:=mul_le_mul V C (by norm_num : (0:ℝ) ≤ 1) (pow_nonneg RP.le L)
    nlinarith [mul_pos TP (show 0 < geoPrefix r L by linarith)]
  exact ⟨TP,G,A,U,A1,T⟩

theorem earlyEffective_sum (r p : ℝ) (m L : ℕ) :
    ∑ i∈range m,earlyEffective r p m L i=earlyTotal r p m L := by
  unfold earlyEffective earlyTotal geoPrefix;rw [mul_sum]

theorem earlyEffective_equalizer (r p : ℝ) (m L i : ℕ) :
    earlyEffective r p m L i-(r-1)*∑ j∈range i,earlyEffective r p m L j=lowGain r p m L-p := by
  have E : r^i-(r-1)*geoPrefix r i=1 := by linarith [geoPrefix_mul r i,geoPrefix_succ r i]
  unfold earlyEffective
  rw [←mul_sum,←show geoPrefix r i=∑ j∈range i,r^j from rfl]
  nlinarith [congrArg (fun x=>x*(lowGain r p m L-p)) E]

def tailEffective (r p : ℝ) (m L i : ℕ) :=
  lowGain r p m L+(r-1)*maxCum r (lowGain r p m L) (earlyTotal r p m L) i

theorem tailEffective_sum (r p : ℝ) (m L i : ℕ) :
    ∑ j∈range i,tailEffective r p m L j =
      maxCum r (lowGain r p m L) (earlyTotal r p m L) i-earlyTotal r p m L := by
  induction i with
  | zero => simp [maxCum,geoPrefix]
  | succ i IH =>
    rw [sum_range_succ,IH,tailEffective,maxCum_succ];ring

theorem tailEffective_equalizer (r p : ℝ) (m L i : ℕ) :
    tailEffective r p m L i-(r-1)*(earlyTotal r p m L+∑ j∈range i,tailEffective r p m L j)=lowGain r p m L := by
  rw [tailEffective_sum,tailEffective];ring

#print axioms low_gain_properties
#print axioms earlyEffective_equalizer
#print axioms tailEffective_sum
#print axioms tailEffective_equalizer
end
end DecisionStoppingErasedAdvice
