import MathProofs.ThreeWiseSharp.OddTVAttain
import MathProofs.ThreeWiseSharp.OddTVBranch

namespace OddTVBranch
open Set
noncomputable section

def left (m j : ℕ) (l : ℝ) := base m+l/((j+1:ℕ):ℝ)
def right (m : ℕ) (l : ℝ) := base m+l
def high (m j : ℕ) (l w : ℝ) := if j=0 then base m else base m+(l-(w-base m))/(j:ℝ)
def low (m j : ℕ) (l : ℝ) := base m-l/((m-j:ℕ):ℝ)

theorem base_pos (m : ℕ) : 0<base m := by unfold base; positivity

theorem base_lt_one (m : ℕ) (hm : 0<m) : base m<1 := by
  unfold base
  exact (div_lt_one (by positivity)).mpr (by exact_mod_cast (show 1<m+1 by omega))

theorem window_nonempty (m j : ℕ) (l : ℝ) (hl : 0≤l) :
    left m j l≤right m l := by
  unfold left right
  have H : 1≤((j+1:ℕ):ℝ) := by exact_mod_cast (show 1≤j+1 by omega)
  exact add_le_add_left (div_le_self hl H) _

theorem feasible_to_window (m j : ℕ) (l w u v : ℝ) (h : Feasible m j l w u v) :
    w∈Icc (left m j l) (right m l) ∧ l≤((m-j:ℕ):ℝ)*base m := by
  have hJ : 0≤(j:ℝ) := by positivity
  have hJ1 : 0<(j:ℝ)+1 := by positivity
  have h_wa := h.wa
  have h_ua := h.ua
  have h_uw := h.uw
  have h_v := h.vzero
  refine ⟨⟨?_,?_⟩,?_⟩
  · unfold left
    rw [Nat.cast_add,Nat.cast_one]
    have H := mul_le_mul_of_nonneg_left (sub_le_sub_right h_uw (base m)) hJ
    have B : l/((j:ℝ)+1)≤w-base m := (div_le_iff₀ hJ1).mpr (by nlinarith only [H,h.upperMass])
    linarith
  · unfold right
    have H := mul_nonneg hJ (sub_nonneg.mpr h_ua)
    linarith only [H,h.upperMass]
  · have H := mul_nonneg (show (0:ℝ)≤(m-j:ℕ) by positivity) h_v
    nlinarith only [H,h.lowerMass]

theorem feasible_window_values (m j : ℕ) (hj : j<m) (l w u v : ℝ)
    (h : Feasible m j l w u v) :
    (j=0 ∨ u=high m j l w) ∧ v=low m j l := by
  have hR : (0:ℝ)<((m-j:ℕ):ℝ) := by exact_mod_cast (show 0<m-j by omega)
  have hv : v=low m j l := by
    unfold low
    have E : l/((m-j:ℕ):ℝ)=base m-v := by
      apply (div_eq_iff hR.ne').mpr
      nlinarith only [h.lowerMass]
    rw [E]; ring
  refine ⟨?_,hv⟩
  by_cases H : j=0
  · exact Or.inl H
  · right
    have hJ : (j:ℝ)≠0 := by exact_mod_cast H
    have E : (l-(w-base m))/(j:ℝ)=u-base m := by
      apply (div_eq_iff hJ).mpr
      nlinarith only [h.upperMass]
    unfold high
    rw [if_neg H,E]
    ring

theorem window_to_feasible (m j : ℕ) (hj : j<m) (l w : ℝ) (hl : 0≤l)
    (hlR : l≤((m-j:ℕ):ℝ)*base m) (hw : w∈Icc (left m j l) (right m l)) :
    Feasible m j l w (high m j l w) (low m j l) := by
  let a := base m
  have hA : 0<a := base_pos _
  have hm : 0<m := by omega
  have hR : (0:ℝ)<((m-j:ℕ):ℝ) := by exact_mod_cast (show 0<m-j by omega)
  have hM : ((m-j:ℕ):ℝ)≤m := by exact_mod_cast (Nat.sub_le _ _)
  have hwlo := hw.1
  have hwhi := hw.2
  have hJ1 : (0:ℝ)<((j+1:ℕ):ℝ) := by positivity
  have hwa : a≤w := (le_add_of_nonneg_right (div_nonneg hl hJ1.le)).trans hwlo
  have hw1 : w≤1 := by
    have H := mul_le_mul_of_nonneg_right hM hA.le
    have HE : ((m:ℝ)+1)*a=1 := by simpa [a] using sum_base m
    change w≤a+l at hwhi
    nlinarith only [H,HE,hwhi,hlR]
  have hv : 0≤low m j l ∧ low m j l≤a := by
    unfold low
    exact ⟨sub_nonneg.mpr ((div_le_iff₀ hR).mpr (by simpa only [mul_comm] using hlR)),
      sub_le_self _ (div_nonneg hl hR.le)⟩
  have hVL : ((m-j:ℕ):ℝ)*(a-low m j l)=l := by
    unfold low a
    rw [sub_sub_cancel,mul_comm,div_mul_cancel₀ _ hR.ne']
  refine ⟨hj.le,hwa,hw1,?_,?_,hv.1,hv.2,?_,hVL⟩
  all_goals by_cases H : j=0
  · simp [high,H,a]
  · unfold high
    rw [if_neg H]
    apply le_add_of_nonneg_right
    apply div_nonneg _ (by positivity)
    change w≤a+l at hwhi
    linarith
  · simp [high,H,a,hwa]
  · unfold high
    rw [if_neg H]
    have hJ : (0:ℝ)<j := by exact_mod_cast Nat.pos_of_ne_zero H
    have h := (div_le_iff₀ hJ1).mp (show l/((j+1:ℕ):ℝ)≤w-a from by
      change a+l/((j+1:ℕ):ℝ)≤w at hwlo
      linarith)
    rw [Nat.cast_add,Nat.cast_one] at h
    have H' : (l-(w-a))/(j:ℝ)≤w-a := (div_le_iff₀ hJ).mpr (by nlinarith only [h])
    linarith
  · have t : w=a+l := by
      change a+l/((j+1:ℕ):ℝ)≤w at hwlo
      change w≤a+l at hwhi
      simp [H] at hwlo
      exact le_antisymm hwhi hwlo
    simp [high,H,t,a]
  · unfold high
    rw [if_neg H]
    have hJ : (j:ℝ)≠0 := by exact_mod_cast H
    change w-a+(j:ℝ)*(a+(l-(w-a))/(j:ℝ)-a)=l
    rw [add_sub_cancel_left,mul_comm,div_mul_cancel₀ _ hJ]
    ring

theorem branch_certificate (m j : ℕ) (hj : j<m) (l : ℝ) (hl : 0≤l)
    (hf : l≤((m-j:ℕ):ℝ)*base m) :
    ∃ w∈Icc (left m j l) (right m l),
      Feasible m j l w (high m j l w) (low m j l) ∧
      ((j=0 ∧ w=right m l) ∨ (0<j ∧
        let f := indicator (base m) l (low m j l) (j-1) (m-j)
        (w=left m j l ∧ 0≤ f (left m j l)) ∨
        (w=right m l ∧ f (right m l)≤0) ∨
        (f w=0 ∧ ∀ t∈Icc (left m j l) (right m l), f t=0 → t=w))) ∧
      ∀ t u v, Feasible m j l t u v →
        levelScore m j w (high m j l w) (low m j l)≤levelScore m j t u v := by
  have h_ord := window_nonempty m j l hl
  by_cases H : j=0
  · have W : right m l∈Icc (left m j l) (right m l) := ⟨h_ord,le_rfl⟩
    refine ⟨right m l,W,window_to_feasible m j hj l _ hl hf W,Or.inl ⟨H,rfl⟩,?_⟩
    intro t u v T
    have tv := (feasible_window_values m j hj l t u v T).2
    have ht := T.upperMass
    rw [H] at ht
    simp only [Nat.cast_zero,zero_mul,add_zero] at ht
    have E : t=right m l := by unfold right; linarith
    rw [tv,E]
    simp [levelScore,H]
  · have hJ : 0<j := Nat.pos_of_ne_zero H
    have hj1 : j-1+1=j := by omega
    have mid (w : ℝ) : middle (base m) l (j-1) w=high m j l w := by
      simp only [middle,high,if_neg H,hj1]
    have hv0 : 0≤low m j l :=
      (window_to_feasible m j hj l (left m j l) hl hf ⟨le_rfl,h_ord⟩).vzero
    have hv1 : low m j l<1 :=
      ((window_to_feasible m j hj l (left m j l) hl hf ⟨le_rfl,h_ord⟩).va).trans_lt (base_lt_one m (by omega))
    have hp (t : ℝ) (ht : t∈Icc (left m j l) (right m l)) :
        0≤middle (base m) l (j-1) t ∧ middle (base m) l (j-1) t<1 ∧
        t-middle (base m) l (j-1) t<1 := by
      have F := window_to_feasible m j hj l t hl hf ht
      have ht1 : high m j l t<1 := by
        let u := high m j l t
        let v := low m j l
        have hsumJ : (j:ℝ)+((m-j:ℕ):ℝ)=m := by
          exact_mod_cast (show j+(m-j)=m by omega)
        have hS : ((m:ℝ)+1)*base m=1 := by simpa using sum_base m
        have hS' := congrArg (fun p : ℝ=>p*base m) hsumJ
        have hu0 : 0≤u := (base_nonneg m).trans F.ua
        have hu1 : (1:ℝ)≤j := by exact_mod_cast hJ
        have h1 := mul_nonneg (sub_nonneg.mpr hu1) hu0
        have h2 := mul_nonneg (show (0:ℝ)≤(m-j:ℕ) by positivity) F.vzero
        have E : t+(j:ℝ)*u+((m-j:ℕ):ℝ)*v=1 :=
          by nlinarith only [F.upperMass,F.lowerMass,hS,hS']
        change u<1
        nlinarith only [E,h1,h2,F.uw]
      rw [mid]
      refine ⟨(base_nonneg m).trans F.ua,ht1,?_⟩
      linarith only [F.wone,F.ua,base_pos m]
    obtain ⟨w,hW,hcert,hmin⟩ :=
      score_branch_minimizer (base m) l (low m j l) (left m j l) (right m l)
        (j-1) (m-j) h_ord hv0 hv1 hp
    refine ⟨w,hW,window_to_feasible m j hj l w hl hf hW,Or.inr ⟨hJ,hcert⟩,?_⟩
    intro t u v T
    have tv := feasible_window_values m j hj l t u v T
    have hu := tv.1.resolve_left H
    rw [hu,tv.2]
    have he (z : ℝ) : score (base m) l (low m j l) (j-1) (m-j) z=
        levelScore m j z (high m j l z) (low m j l) := by
      unfold score levelScore
      rw [mid,hj1]
      ring
    simpa only [he] using hmin t (feasible_to_window m j l t u v T).1

#print axioms window_to_feasible
#print axioms branch_certificate
end
end OddTVBranch
