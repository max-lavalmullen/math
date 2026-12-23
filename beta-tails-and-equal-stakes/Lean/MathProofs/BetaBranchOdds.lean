import MathProofs.BetaBranchInverse
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The exact left-to-right odds integrand for the matched level branches. -/
namespace BetaTails
open Set

noncomputable section

def leftAtLevel (A s : ℝ) : ℝ :=
  if h : 0 < A ∧ 0 < s then Classical.choose (leftLevel_existsUnique h.1 h.2).exists else 0

def rightAtLevel (A s : ℝ) : ℝ :=
  if h : 0 < A ∧ 0 < s then Classical.choose (rightLevel_existsUnique h.1 h.2).exists else 0

theorem leftAtLevel_spec {A s : ℝ} (hA : 0 < A) (hs : 0 < s) :
    leftAtLevel A s ∈ Ioo 0 1 ∧ leftLevel A (leftAtLevel A s) = s := by
  rw [leftAtLevel,dif_pos ⟨hA,hs⟩]
  exact Classical.choose_spec (leftLevel_existsUnique hA hs).exists

theorem rightAtLevel_spec {A s : ℝ} (hA : 0 < A) (hs : 0 < s) :
    rightAtLevel A s ∈ Ioo 0 A ∧ rightLevel A (rightAtLevel A s) = s := by
  rw [rightAtLevel,dif_pos ⟨hA,hs⟩]
  exact Classical.choose_spec (rightLevel_existsUnique hA hs).exists

theorem leftAtLevel_strictMono {A : ℝ} (hA : 0 < A) :
    StrictMonoOn (leftAtLevel A) (Ioi 0) := by
  intro s hs t ht h
  obtain ⟨hS, hES⟩ := leftAtLevel_spec hA hs
  obtain ⟨hT, hET⟩ := leftAtLevel_spec hA ht
  by_contra! hnot
  have hm := (leftLevel_strictMono hA).monotoneOn ⟨hT.1.le,hT.2⟩ ⟨hS.1.le,hS.2⟩ hnot
  rw [hET,hES] at hm
  exact h.not_ge hm

theorem rightAtLevel_strictMono {A : ℝ} (hA : 0 < A) :
    StrictMonoOn (rightAtLevel A) (Ioi 0) := by
  intro s hs t ht h
  obtain ⟨hS, hES⟩ := rightAtLevel_spec hA hs
  obtain ⟨hT, hET⟩ := rightAtLevel_spec hA ht
  by_contra! hnot
  have hm := (rightLevel_strictMono hA).monotoneOn ⟨hT.1.le,hT.2⟩ ⟨hS.1.le,hS.2⟩ hnot
  rw [hET,hES] at hm
  exact h.not_ge hm

def meanOddsWeight (A δ s : ℝ) : ℝ :=
  let u := leftAtLevel A s
  let v := rightAtLevel A s
  (v/u) * ((A+u)/(A-v)) ^ δ

theorem branch_fraction_strictMono {A : ℝ} (hA : 0 < A) :
    StrictMonoOn (fun s => (A+leftAtLevel A s)/(A-rightAtLevel A s)) (Ioi 0) := by
  intro s hs t ht hst
  have hL := leftAtLevel_strictMono hA hs ht hst
  have hR := rightAtLevel_strictMono hA hs ht hst
  have hS := leftAtLevel_spec hA hs
  have hT := rightAtLevel_spec hA ht
  have hRs := rightAtLevel_spec hA hs
  have hDs := sub_pos.mpr hRs.1.2
  have hDt := sub_pos.mpr hT.1.2
  have hNs := add_pos hA hS.1.1
  have hD : A-rightAtLevel A t < A-rightAtLevel A s := sub_lt_sub_left hR A
  exact ((div_lt_div_iff₀ hDs hDt).2 (calc
    _ < (A+leftAtLevel A s)*(A-rightAtLevel A s) := mul_lt_mul_of_pos_left hD hNs
    _ < _ := mul_lt_mul_of_pos_right (add_lt_add_left hL A) hDs))

theorem meanOddsWeight_strictMono {A δ : ℝ} (hA : 1 ≤ A) (hδ : 0 ≤ δ)
    (hstrict : 1 < A ∨ 0 < δ) : StrictMonoOn (meanOddsWeight A δ) (Ioi 0) := by
  intro s hs t ht hst
  have hA₀ : 0 < A := zero_lt_one.trans_le hA
  obtain ⟨hsL,hsLE⟩ := leftAtLevel_spec hA₀ hs
  obtain ⟨htL,htLE⟩ := leftAtLevel_spec hA₀ ht
  obtain ⟨hsR,hsRE⟩ := rightAtLevel_spec hA₀ hs
  obtain ⟨htR,htRE⟩ := rightAtLevel_spec hA₀ ht
  have hU := leftAtLevel_strictMono hA₀ hs ht hst
  have hFrac := branch_fraction_strictMono hA₀ hs ht hst
  have hPos : 0 < (A+leftAtLevel A s)/(A-rightAtLevel A s) :=
    div_pos (add_pos hA₀ hsL.1) (sub_pos.mpr hsR.2)
  have hRatT : 0 < rightAtLevel A t / leftAtLevel A t := div_pos htR.1 htL.1
  have hPow := Real.rpow_le_rpow hPos.le hFrac.le hδ
  dsimp only [meanOddsWeight]
  rcases lt_or_eq_of_le hA with hG | hE
  · have hRatio := matched_slope_strict hG hsL.1 hU htL.2 hsR.1 hsR.2 htR.1 htR.2
      (hsLE.trans hsRE.symm) (htLE.trans htRE.symm)
    exact (mul_lt_mul_of_pos_right hRatio (Real.rpow_pos_of_pos hPos δ)).trans_le
      (mul_le_mul_of_nonneg_left hPow hRatT.le)
  · subst A
    have hδ' := hstrict.resolve_left (lt_irrefl _)
    have hsRatio := matched_ratio_symmetric hsL hsR (hsLE.trans hsRE.symm)
    have htRatio := matched_ratio_symmetric htL htR (htLE.trans htRE.symm)
    rw [hsRatio,htRatio,one_mul,one_mul]
    exact Real.rpow_lt_rpow hPos.le hFrac hδ'

#print axioms leftAtLevel_strictMono
#print axioms rightAtLevel_strictMono
#print axioms meanOddsWeight_strictMono
end
end BetaTails
