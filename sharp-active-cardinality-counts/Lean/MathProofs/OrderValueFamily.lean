import MathProofs.OrderValueModel

namespace OrderValue
open scoped BigOperators
open Finset
noncomputable section

def suffix {n : ℕ} (X : Law n) (a : ℝ) : ℕ→ℝ
  | 0 => mu X
  | r+1 => (stop X a+((r+1:ℕ):ℝ)*max a (suffix X a r))/((r+2:ℕ):ℝ)

def yLow {n : ℕ} (X : Law n) (a : ℝ) := max a (mu X)
def yHigh {n : ℕ} (X : Law n) (a : ℝ) := stop X a

theorem suffix_pos {n : ℕ} (X : Law n) (a : ℝ) (r : ℕ) (hr : 0<r) :
    suffix X a r=(yLow X a+(r:ℝ)*yHigh X a)/((r+1:ℕ):ℝ) := by
  have HB : yLow X a≤yHigh X a := max_le (stop_ge_level X _) (stop_ge_mu X _)
  have HA : a≤yLow X a := le_max_left _ _
  induction r with
  | zero => omega
  | succ r IH =>
    cases r with
    | zero => simp [suffix,yLow,yHigh]; ring
    | succ k =>
      have hr' : 0<k+1 := Nat.succ_pos _
      have hrec := IH hr'
      let p := ((k+1:ℕ):ℝ)
      let q := ((k+2:ℕ):ℝ)
      let d := ((k+3:ℕ):ℝ)
      have hp : 0≤p := by positivity
      have hq : 0<q := by positivity
      have E : q=p+1 := by dsimp [q,p]; push_cast; ring
      have hA : a≤(yLow X a+p*yHigh X a)/q := by
        apply (le_div_iff₀ hq).mpr
        rw [E]
        have T := mul_le_mul_of_nonneg_left (HA.trans HB) hp
        nlinarith only [HA,T]
      change suffix X a (k+2)=(yLow X a+q*yHigh X a)/d
      change suffix X a (k+1)=(yLow X a+p*yHigh X a)/q at hrec
      rw [suffix,hrec,max_eq_right hA]
      have H : q*((yLow X a+p*yHigh X a)/q)=yLow X a+p*yHigh X a := by
        rw [←mul_div_assoc,mul_div_cancel_left₀ _ hq.ne']
      change (yHigh X a+q*((yLow X a+p*yHigh X a)/q))/d=_
      rw [H]
      congr 1
      rw [E]
      ring

def denominator (m : ℕ) : ℝ := ((m+1:ℕ):ℝ)*((m+2:ℕ):ℝ)

def hiddenFamily {n : ℕ} (X : Law n) (a b : ℝ) (m : ℕ) : ℝ :=
  stop X b/2 + (∑ r∈range (m+1), ((r+1:ℕ):ℝ)*max b (suffix X a r))/denominator m

def revealTerm {n : ℕ} (X : Law n) (a b : ℝ) (r : ℕ) : ℝ :=
  if r=0 then max b (mu X) else max b (yLow X a)+(r:ℝ)*max b (yHigh X a)

def revealedFamily {n : ℕ} (X : Law n) (a b : ℝ) (m : ℕ) : ℝ :=
  stop X b/2 + (∑ r∈range (m+1), revealTerm X a b r)/denominator m

theorem denom_pos (m : ℕ) : 0<denominator m := by unfold denominator; positivity

theorem scalar_max_mul (c x y : ℝ) (hc : 0<c) : c*max x (y/c)=max (c*x) y := by
  rcases le_total x (y/c) with H|H
  · rw [max_eq_right H,max_eq_right (by simpa only [mul_comm c x] using (le_div_iff₀ hc).mp H),←mul_div_assoc,mul_div_cancel_left₀ _ hc.ne']
  · rw [max_eq_left H,max_eq_left (by simpa only [mul_comm c x] using (div_le_iff₀ hc).mp H)]

theorem family_term_classes {n : ℕ} (X : Law n) (a b : ℝ) (r : ℕ) (hr : 0<r) :
    ((r+1:ℕ):ℝ)*max b (suffix X a r)=
      max (((r+1:ℕ):ℝ)*b) (yLow X a+(r:ℝ)*yHigh X a) := by
  rw [suffix_pos X a r hr,scalar_max_mul _ _ _ (by positivity)]

theorem regime_gap_term (A B b r : ℝ) (hr : 0≤r) (hA : A≤b) (hB : b≤B) :
    b+r*B-max ((r+1)*b) (A+r*B)=min (b-A) (r*(B-b)) := by
  rcases le_total ((r+1)*b) (A+r*B) with H|H
  · rw [max_eq_right H,min_eq_left (by nlinarith only [H])]
    ring
  · rw [max_eq_left H,min_eq_right (by nlinarith only [H])]
    ring

theorem outside_no_gap {n : ℕ} (X : Law n) (a b : ℝ) (m : ℕ)
    (h : b≤yLow X a ∨ yHigh X a≤b) :
    revealedFamily X a b m=hiddenFamily X a b m := by
  unfold revealedFamily hiddenFamily
  congr 1
  apply congrArg (fun t : ℝ=>t/denominator m)
  apply sum_congr rfl
  intro r _
  by_cases e : r=0
  · subst r; norm_num [revealTerm,suffix]
  have hr : 0<r := Nat.pos_of_ne_zero e
  rw [revealTerm,if_neg e,family_term_classes X a b r hr]
  have HB : yLow X a≤yHigh X a := max_le (stop_ge_level X _) (stop_ge_mu X _)
  push_cast
  rcases h with h|h
  · rw [max_eq_right h,max_eq_right (h.trans HB)]
    have Q := mul_le_mul_of_nonneg_left (h.trans HB) (show 0≤(r:ℝ) by positivity)
    rw [max_eq_right (by nlinarith only [h,Q])]
  · rw [max_eq_left (HB.trans h),max_eq_left h]
    have Q := mul_le_mul_of_nonneg_left h (show 0≤(r:ℝ) by positivity)
    rw [max_eq_left (by nlinarith only [HB.trans h,Q])]
    ring

theorem family_gap {n : ℕ} (X : Law n) (a b : ℝ) (m : ℕ)
    (hA : yLow X a≤b) (hB : b≤yHigh X a) :
    revealedFamily X a b m-hiddenFamily X a b m=
      (∑ r∈range (m+1), min (b-yLow X a) ((r:ℝ)*(yHigh X a-b)))/denominator m := by
  unfold revealedFamily hiddenFamily
  rw [add_sub_add_left_eq_sub,←sub_div,←sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro r _
  by_cases e : r=0
  · subst r
    norm_num [revealTerm,suffix,min_eq_right (sub_nonneg.mpr hA)]
  have hr : 0<r := Nat.pos_of_ne_zero e
  rw [revealTerm,if_neg e,family_term_classes X a b r hr,max_eq_left hA,max_eq_right hB,Nat.cast_add,Nat.cast_one]
  exact regime_gap_term _ _ _ _ (by positivity) hA hB

theorem sum_naturals (m : ℕ) : (∑ r∈range (m+1),(r:ℝ))=(m:ℝ)*((m:ℝ)+1)/2 := by
  induction m with
  | zero => simp
  | succ m IH =>
      rw [sum_range_succ,IH]
      push_cast
      ring

theorem family_revealed_central {n : ℕ} (X : Law n) (a b : ℝ) (m : ℕ)
    (hA : yLow X a≤b) (hB : b≤yHigh X a) :
    revealedFamily X a b m=stop X b/2+(b+(m:ℝ)*yHigh X a/2)/((m+2:ℕ):ℝ) := by
  have hmu : mu X≤b := (le_max_right _ _).trans hA
  unfold revealedFamily denominator
  have E (r : ℕ) : revealTerm X a b r=b+(r:ℝ)*yHigh X a := by
    by_cases e:r=0
    · subst r; simp [revealTerm,max_eq_left hmu]
    · simp [revealTerm,e,max_eq_left hA,max_eq_right hB]
  simp only [E,sum_add_distrib,sum_const,nsmul_eq_mul,card_range,←sum_mul,sum_naturals]
  have H : ((m+1:ℕ):ℝ)≠0 := by positivity
  have J : ((m+2:ℕ):ℝ)≠0 := by positivity
  field_simp [H,J]
  push_cast
  ring

#print axioms suffix_pos
#print axioms family_gap
#print axioms family_revealed_central
end
end OrderValue
