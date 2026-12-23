import MathProofs.OrderValueMomentPanelCompression
namespace OrderValue
open Finset
noncomputable section
set_option maxHeartbeats 1500000

def tangentAtom (j:ℕ):ℝ:=(j:ℝ)+1
def tangentSlope (q a:ℝ):ℝ:=(q+1)*a^q
def powerTangent (q a x:ℝ):ℝ:=tangentSlope q a*x-q*a^(q+1)

theorem tangentAtom_pos (j:ℕ):0<tangentAtom j:=by unfold tangentAtom;positivity
theorem tangentAtom_lt {i j:ℕ}(h:i<j):tangentAtom i<tangentAtom j:=by
  unfold tangentAtom;exact add_lt_add_right (by exact_mod_cast h) 1
theorem tangentAtom_le {i j:ℕ}(h:i≤j):tangentAtom i≤tangentAtom j:=by
  unfold tangentAtom;exact add_le_add_right (by exact_mod_cast h) 1

theorem powerTangent_self (q a:ℝ)(ha:0<a):powerTangent q a a=a^(q+1):=by
  unfold powerTangent tangentSlope
  rw [Real.rpow_add ha,Real.rpow_one]
  ring

theorem powerTangent_strict (q a x:ℝ)(hq:0<q)(ha:0<a)(hx:0≤x)(he:x≠a):
    powerTangent q a x<x^(q+1):=by
  have E:x/a≠1:=by intro H;apply he;exact (div_eq_one_iff_eq ha.ne').1 H
  have N:0≤x/a:=div_nonneg hx ha.le
  have H:=one_add_mul_self_lt_rpow_one_add (s:=x/a-1) (p:=q+1) (by linarith) (sub_ne_zero.mpr E) (by linarith)
  rw [show 1+(x/a-1)=x/a by ring,Real.div_rpow hx ha.le] at H
  have A:0<a^(q+1):=Real.rpow_pos_of_pos ha _
  have B:((1+(q+1)*(x/a-1))*a^(q+1))<x^(q+1):=(lt_div_iff₀ A).1 H
  have F:(1+(q+1)*(x/a-1))*a^(q+1)=powerTangent q a x:=by
    unfold powerTangent tangentSlope
    rw [Real.rpow_add ha,Real.rpow_one]
    field_simp [ha.ne'] <;> ring
  rwa [F] at B

theorem powerTangent_le (q a x:ℝ)(hq:0<q)(ha:0<a)(hx:0≤x):
    powerTangent q a x≤x^(q+1):=by
  rcases eq_or_ne x a with rfl|h
  · exact (powerTangent_self q _ ha).le
  · exact (powerTangent_strict q a x hq ha hx h).le

def slopeJump (q:ℝ)(j:ℕ):ℝ:=tangentSlope q (tangentAtom (j+1))-tangentSlope q (tangentAtom j)
def crossStrike (q:ℝ)(j:ℕ):ℝ:=
  q*((tangentAtom (j+1))^(q+1)-(tangentAtom j)^(q+1))/slopeJump q j

theorem slopeJump_pos (q:ℝ)(hq:0<q)(j:ℕ):0<slopeJump q j:=by
  unfold slopeJump tangentSlope
  have P: (tangentAtom j)^q < (tangentAtom (j+1))^q :=
    Real.rpow_lt_rpow (tangentAtom_pos j).le (tangentAtom_lt (by omega)) hq
  have Q:=mul_lt_mul_of_pos_left P (show 0<q+1 by linarith)
  linarith

theorem powerTangent_difference (q:ℝ)(hq:0<q)(j:ℕ)(x:ℝ):
    powerTangent q (tangentAtom (j+1)) x-powerTangent q (tangentAtom j) x=
    slopeJump q j*(x-crossStrike q j):=by
  have S: slopeJump q j≠0:=(slopeJump_pos q hq j).ne'
  unfold crossStrike
  rw [mul_sub,mul_comm (slopeJump q j) (_ / _),div_mul_cancel₀ _ S]
  unfold powerTangent slopeJump
  ring

theorem crossStrike_bounds (q:ℝ)(hq:0<q)(j:ℕ):
    tangentAtom j<crossStrike q j ∧ crossStrike q j<tangentAtom (j+1):=by
  have lt:tangentAtom j<tangentAtom (j+1):=tangentAtom_lt (by omega)
  have L:=powerTangent_strict q (tangentAtom (j+1)) (tangentAtom j) hq (tangentAtom_pos _)
    (tangentAtom_pos _).le lt.ne
  rw [←powerTangent_self q _ (tangentAtom_pos j)] at L
  have D:=powerTangent_difference q hq j (tangentAtom j)
  have Q:slopeJump q j*(tangentAtom j-crossStrike q j)<0:=by linarith
  have Q':tangentAtom j-crossStrike q j<0:=by
    by_contra H
    exact (not_lt_of_ge (mul_nonneg (slopeJump_pos q hq j).le (le_of_not_gt H))) Q
  have R:=powerTangent_strict q (tangentAtom j) (tangentAtom (j+1)) hq (tangentAtom_pos _)
    (tangentAtom_pos _).le lt.ne.symm
  rw [←powerTangent_self q _ (tangentAtom_pos (j+1))] at R
  have D':=powerTangent_difference q hq j (tangentAtom (j+1))
  have W:0<slopeJump q j*(tangentAtom (j+1)-crossStrike q j):=by linarith
  have W':0<tangentAtom (j+1)-crossStrike q j:=(mul_pos_iff_of_pos_left (slopeJump_pos q hq j)).1 W
  exact ⟨by linarith,by linarith⟩

def powerPanelEnvelope (q:ℝ):ℕ→ℝ→ℝ
  | 0,x=>powerTangent q (tangentAtom 0) x
  | k+1,x=>powerPanelEnvelope q k x+slopeJump q k*max 0 (x-crossStrike q k)

theorem powerPanelEnvelope_tail (q:ℝ)(hq:0<q)(k:ℕ)(x:ℝ)(hx:tangentAtom k≤x):
    powerPanelEnvelope q k x=powerTangent q (tangentAtom k) x:=by
  induction k with
  | zero=>rfl
  | succ k ih=>
    have h:tangentAtom k≤x:=(tangentAtom_le (by omega)).trans hx
    have H:crossStrike q k≤x:=(crossStrike_bounds q hq k).2.le.trans hx
    rw [powerPanelEnvelope,ih h,max_eq_right (sub_nonneg.mpr H),←powerTangent_difference q hq k x]
    ring

theorem powerPanelEnvelope_le (q:ℝ)(hq:0<q)(k:ℕ)(x:ℝ)(hx:0≤x):
    powerPanelEnvelope q k x≤x^(q+1):=by
  induction k with
  | zero=>exact powerTangent_le q _ x hq (tangentAtom_pos _) hx
  | succ k ih=>
    by_cases h:crossStrike q k≤x
    · have H:tangentAtom k≤x:=(crossStrike_bounds q hq k).1.le.trans h
      rw [powerPanelEnvelope,powerPanelEnvelope_tail q hq k x H,max_eq_right (sub_nonneg.mpr h),←powerTangent_difference q hq k x]
      conv_lhs=>ring
      exact powerTangent_le q _ x hq (tangentAtom_pos _) hx
    · simp [powerPanelEnvelope,max_eq_left (sub_nonpos.mpr (le_of_not_ge h))]
      exact ih

theorem powerPanelEnvelope_eq_iff (q:ℝ)(hq:0<q)(k:ℕ)(x:ℝ)(hx:0≤x):
    powerPanelEnvelope q k x=x^(q+1) ↔ ∃ j:Fin (k+1),x=tangentAtom j.val:=by
  induction k with
  | zero=>
    change powerTangent q (tangentAtom 0) x=x^(q+1) ↔ _
    constructor
    · intro H
      by_cases E:x=tangentAtom 0
      · exact ⟨0,E⟩
      · exact False.elim ((ne_of_lt (powerTangent_strict q _ x hq (tangentAtom_pos _) hx E)) H)
    · rintro ⟨j,rfl⟩
      have E:j.val=0:=by omega
      rw [E,powerTangent_self q _ (tangentAtom_pos _)]
  | succ k ih=>
    by_cases h:crossStrike q k≤x
    · have H:tangentAtom k≤x:=(crossStrike_bounds q hq k).1.le.trans h
      rw [powerPanelEnvelope,powerPanelEnvelope_tail q hq k x H,max_eq_right (sub_nonneg.mpr h),←powerTangent_difference q hq k x]
      have S:powerTangent q (tangentAtom k) x+(powerTangent q (tangentAtom (k+1)) x-powerTangent q (tangentAtom k) x)=powerTangent q (tangentAtom (k+1)) x:=by ring
      rw [S]
      constructor
      · intro A
        by_cases E:x=tangentAtom (k+1)
        · exact ⟨⟨k+1,by omega⟩,E⟩
        · exact False.elim ((ne_of_lt (powerTangent_strict q _ x hq (tangentAtom_pos _) hx E)) A)
      · rintro ⟨j,hj⟩
        have J:j.val=k+1:=by
          by_contra ne
          have jle:j.val≤k:=by omega
          have A:=tangentAtom_le jle
          rw [hj] at h
          linarith only [A,h,(crossStrike_bounds q hq k).1]
        rw [hj,J,powerTangent_self q _ (tangentAtom_pos _)]
    · rw [powerPanelEnvelope,max_eq_left (sub_nonpos.mpr (le_of_not_ge h)),mul_zero,add_zero,ih]
      constructor
      · rintro ⟨j,hj⟩
        exact ⟨⟨j.val,by omega⟩,hj⟩
      · rintro ⟨j,hj⟩
        have J:j.val<k+1:=by
          by_contra N
          have E:j.val=k+1:=by omega
          apply h
          rw [hj,E]
          exact (crossStrike_bounds q hq k).2.le
        exact ⟨⟨j.val,J⟩,hj⟩

#print axioms powerTangent_strict
#print axioms crossStrike_bounds
#print axioms powerPanelEnvelope_le
#print axioms powerPanelEnvelope_eq_iff
end
end OrderValue
