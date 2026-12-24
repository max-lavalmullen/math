import MathProofs.OrderValueHeterogeneousSure.Cardinality
import MathProofs.OrderValueSharp
namespace OrderValue
namespace HeterogeneousSure
open Finset
noncomputable section
variable {α:Type*}[DecidableEq α] {n:ℕ} (X:Law n) {c:α→NNReal} {B:ℝ} {U:Finset α}
variable (M:Recurrences (stop X) c B U) (a:NNReal)
variable (constant:∀ i∈U,c i=a)
include constant

theorem repeated_top (S:Finset α)(hs:S⊆U)(ne:S.Nonempty):
    top c S=a:=by
  apply le_antisymm
  · apply top_le c (NNReal.coe_nonneg a)
    intro i hi;rw [constant i (hs hi)]
  · obtain ⟨i,hi⟩:=ne
    rw [←constant i (hs hi)]
    exact le_top c hi

theorem repeated_H (S:Finset α)(hs:S⊆U):
    M.H S=suffix X a S.card:=by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases emp:S=∅
    · subst S; simp [h_empty M,suffix,stop_zero_eq]
    · have ne:=nonempty_iff_ne_empty.mpr emp
      have cp:0<S.card:=card_pos.mpr ne
      have E:=M.h_rec S hs
      rw [repeated_top a constant S hs ne] at E
      have W:(∑ i∈S,max (c i:ℝ) (M.H (S.erase i)))=(S.card:ℝ)*max (a:ℝ) (suffix X a (S.card-1)):=by
        calc
          _=∑ i∈S,max (a:ℝ) (suffix X a (S.card-1)):=by
            apply sum_congr rfl
            intro i hi
            rw [constant i (hs hi),ih _ (erase_ssubset hi) ((erase_subset i S).trans hs),card_erase_of_mem hi]
          _=_:=by simp
      rw [W] at E
      let k:=S.card-1
      have T:S.card=k+1:=by dsimp [k];omega
      rw [T] at E ⊢
      simp only [Nat.add_sub_cancel] at E
      rw [suffix]
      push_cast at *
      apply (eq_div_iff (by positivity: (k:ℝ)+2≠0)).mpr
      nlinarith only [E]

theorem repeated_R_central (S:Finset α)(hs:S⊆U)
    (muB:mu X≤B)(aB:B≤stop X a):
    ((S.card:ℝ)+1)*M.R S=B+(S.card:ℝ)*stop X a:=by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases emp:S=∅
    · subst S; simp [r_empty M,max_eq_left (show stop X 0≤B by simpa [stop_zero_eq] using muB)]
    · have ne:=nonempty_iff_ne_empty.mpr emp
      have cp:0<S.card:=card_pos.mpr ne
      have cp':0<(S.card:ℝ):=by exact_mod_cast cp
      have E:=M.r_rec S hs
      rw [repeated_top a constant S hs ne,max_eq_right aB] at E
      have W:(∑ i∈S,M.R (S.erase i))=B+((S.card:ℝ)-1)*stop X a:=by
        calc
          _=∑ i∈S,(B+((S.card:ℝ)-1)*stop X a)/(S.card:ℝ):=by
            apply sum_congr rfl
            intro i hi
            have I:=ih _ (erase_ssubset hi) ((erase_subset i S).trans hs)
            rw [card_erase_of_mem hi,Nat.cast_sub (by omega:1≤S.card),Nat.cast_one] at I
            apply (eq_div_iff cp'.ne').mpr
            linarith only [I]
          _=_:=by simp only [sum_const,nsmul_eq_mul];field_simp
      rw [W] at E
      linarith only [E]

omit constant in
theorem hiddenFamily_step (a B:ℝ)(k:ℕ):
    ((k:ℝ)+3)*hiddenFamily X a B (k+1)=
    stop X B+max B (suffix X a (k+1))+((k:ℝ)+1)*hiddenFamily X a B k:=by
  unfold hiddenFamily denominator
  rw [sum_range_succ]
  push_cast
  have h1: (k:ℝ)+1≠0:=by positivity
  have h2: (k:ℝ)+2≠0:=by positivity
  have h3: (k:ℝ)+3≠0:=by positivity
  field_simp [h1,h2,h3]
  <;> ring

theorem repeated_HB (S:Finset α)(hs:S⊆U)
    (bounds:∀ i∈U,(c i:ℝ)≤B)(muB:mu X≤B):
    M.HB S=hiddenFamily X a B S.card:=by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases emp:S=∅
    · subst S
      rw [hb_empty M (by simpa [stop_zero_eq] using muB)]
      simp [hiddenFamily,denominator,suffix,base,max_eq_left muB]
      <;> ring
    · have ne:=nonempty_iff_ne_empty.mpr emp
      have cp:0<S.card:=card_pos.mpr ne
      have E:=hb_rec_simple M (finite_stage_shape X) bounds S hs
      rw [repeated_H X M a constant S hs] at E
      have W:(∑ i∈S,M.HB (S.erase i))=(S.card:ℝ)*hiddenFamily X a B (S.card-1):=by
        calc
          _=∑ i∈S,hiddenFamily X a B (S.card-1):=by
            apply sum_congr rfl
            intro i hi
            rw [ih _ (erase_ssubset hi) ((erase_subset i S).trans hs),card_erase_of_mem hi]
          _=_:=by simp
      rw [W] at E
      let k:=S.card-1
      have T:S.card=k+1:=by dsimp [k];omega
      have E':((k:ℝ)+3)*M.HB S=stop X B+max B (suffix X a (k+1))+((k:ℝ)+1)*hiddenFamily X a B k:=by
        rw [T] at E
        push_cast at E
        convert E using 2 <;> ring
      rw [T]
      apply mul_left_cancel₀ (show (k:ℝ)+3≠0 by positivity)
      rw [E',hiddenFamily_step X]

omit constant in
theorem revealedFamily_step (a B:ℝ)(k:ℕ)(hA:yLow X a≤B)(hB:B≤yHigh X a):
    ((k:ℝ)+3)*revealedFamily X a B (k+1)=stop X B+
      (B+((k:ℝ)+1)*stop X a)/((k:ℝ)+2)+((k:ℝ)+1)*revealedFamily X a B k:=by
  rw [family_revealed_central X a B (k+1) hA hB,family_revealed_central X a B k hA hB]
  unfold yHigh
  push_cast
  have h2:(k:ℝ)+2≠0:=by positivity
  have h3:(k:ℝ)+3≠0:=by positivity
  field_simp [h2,h3]
  <;> ring

theorem repeated_RB (S:Finset α)(hs:S⊆U)(hA:yLow X a≤B)(hB:B≤yHigh X a):
    M.RB S=revealedFamily X a B S.card:=by
  have muB:mu X≤B:=(le_max_right _ _).trans hA
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases emp:S=∅
    · subst S
      rw [rb_empty M (by simpa [stop_zero_eq] using muB)]
      simp [revealedFamily,denominator,revealTerm,base,max_eq_left muB]
      <;> ring
    · have ne:=nonempty_iff_ne_empty.mpr emp
      have cp:0<S.card:=card_pos.mpr ne
      have E:=M.rb_rec S hs
      have R:=repeated_R_central X M a constant S hs muB hB
      have eqR:M.R S=(B+(S.card:ℝ)*stop X a)/((S.card:ℝ)+1):=by
        apply (eq_div_iff (by positivity: (S.card:ℝ)+1≠0)).mpr
        linarith only [R]
      rw [eqR] at E
      have W:(∑ i∈S,M.RB (S.erase i))=(S.card:ℝ)*revealedFamily X a B (S.card-1):=by
        calc
          _=∑ i∈S,revealedFamily X a B (S.card-1):=by
            apply sum_congr rfl
            intro i hi
            rw [ih _ (erase_ssubset hi) ((erase_subset i S).trans hs),card_erase_of_mem hi]
          _=_:=by simp
      rw [W] at E
      let k:=S.card-1
      have T:S.card=k+1:=by dsimp [k];omega
      have E':((k:ℝ)+3)*M.RB S=stop X B+
          (B+((k:ℝ)+1)*stop X a)/((k:ℝ)+2)+((k:ℝ)+1)*revealedFamily X a B k:=by
        rw [T] at E
        push_cast at E
        convert E using 2 <;> ring
      rw [T]
      apply mul_left_cancel₀ (show (k:ℝ)+3≠0 by positivity)
      rw [E',revealedFamily_step X _ _ _ hA hB]

#print axioms repeated_HB
#print axioms repeated_RB
#print axioms repeated_H
#print axioms repeated_R_central
end
end HeterogeneousSure
end OrderValue
