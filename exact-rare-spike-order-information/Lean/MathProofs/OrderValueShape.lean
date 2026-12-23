import MathProofs.OrderValueFamily
import Mathlib.Tactic.FieldSimp

namespace OrderValue
open scoped BigOperators
open Finset
noncomputable section

def cut (j : ℕ) : ℝ := (j:ℝ)/((j+1:ℕ):ℝ)
def shape (m : ℕ) (t : ℝ) : ℝ := ∑ r∈range (m+1), min t ((r:ℝ)*(1-t))
def affine (m : ℕ) (t : ℝ) : ℝ :=
  1+((m:ℝ)+1)/((m+2:ℕ):ℝ)+t/((m+2:ℕ):ℝ)+t/2

def loss (m j : ℕ) : ℝ := shape m (cut j)/(denominator m*affine m (cut j))

theorem cut_ge (j : ℕ) : 0≤cut j := by unfold cut; positivity
theorem cut_lt (j : ℕ) : cut j<1 := by
  unfold cut
  exact (div_lt_one (by positivity)).mpr (by exact_mod_cast Nat.lt_succ_self j)

theorem cut_mono : Monotone cut := by
  intro a b h
  have H : (a:ℝ)≤b := by exact_mod_cast h
  unfold cut
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  push_cast
  nlinarith

theorem cut_strict : StrictMono cut := by
  intro a b h
  have H : (a:ℝ)<b := by exact_mod_cast h
  unfold cut
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  push_cast
  nlinarith

theorem affine_pos (m : ℕ) (t : ℝ) (ht : 0≤t) : 0<affine m t := by
  unfold affine; positivity

theorem shape_nonneg (m : ℕ) (t : ℝ) (h : 0≤t) (h' : t≤1) : 0≤shape m t :=
  sum_nonneg fun r _=>le_min h (mul_nonneg (by positivity) (sub_nonneg.mpr h'))

theorem loss_nonneg (m j : ℕ) : 0≤loss m j :=
  div_nonneg (shape_nonneg m _ (cut_ge _) (cut_lt _).le)
    (mul_nonneg (denom_pos _).le (affine_pos _ _ (cut_ge _)).le)

theorem cut_iff (r : ℕ) (t : ℝ) :
    ((r:ℝ)*(1-t)≤t ↔ cut r≤t) := by
  unfold cut
  rw [div_le_iff₀ (by positivity)]
  push_cast
  constructor <;> intro H <;> nlinarith only [H]

theorem span_exists (m : ℕ) (t : ℝ) (h : 0≤t) (h1 : t≤1) :
    ∃ j≤m, cut j≤t ∧ t≤(if j<m then cut (j+1) else 1) := by
  induction m with
  | zero =>
    refine ⟨0,le_rfl,?_,?_⟩
    · simpa [cut] using h
    · simpa using h1
  | succ m IH =>
    by_cases ht : cut (m+1)≤t
    · exact ⟨m+1,le_rfl,ht,by simpa using h1⟩
    · have htc : t≤cut (m+1) := le_of_not_ge ht
      obtain ⟨j,hj,hJ,hR⟩ := IH
      refine ⟨j,by omega,hJ,?_⟩
      rw [if_pos (by omega)]
      by_cases r : j<m
      · simpa [r] using hR
      · have E : j=m := by omega
        rw [E]
        exact htc

theorem shape_on_span (m j : ℕ) (hj : j≤m) (t : ℝ)
    (h : cut j≤t) (h' : t≤(if j<m then cut (j+1) else 1)) :
    shape m t=(∑ r∈range (m+1), if r≤j then (r:ℝ)*(1-t) else t) := by
  unfold shape
  apply sum_congr rfl
  intro r hr
  by_cases E : r≤j
  · rw [if_pos E,min_eq_right ((cut_iff r t).mpr ((cut_mono E).trans h))]
  · have hR := mem_range.mp hr
    have hjm : j<m := by omega
    have S : t≤cut r := (by simpa [hjm] using h' : t≤cut (j+1)).trans (cut_mono (by omega))
    rw [if_neg E,min_eq_left]
    unfold cut at S
    have H := (le_div_iff₀ (show 0<((r+1:ℕ):ℝ) by positivity)).mp S
    push_cast at H
    nlinarith only [H]

theorem shape_interpolates (m j : ℕ) (hj : j≤m) (t : ℝ)
    (h : cut j≤t) (h' : t≤(if j<m then cut (j+1) else 1)) :
    let a := cut j
    let b := if j<m then cut (j+1) else 1
    let weight := (t-a)/(b-a)
    0≤weight ∧ weight≤1 ∧ shape m t=(1-weight)*shape m a+weight*shape m b ∧
      affine m t=(1-weight)*affine m a+weight*affine m b := by
  let a := cut j
  let b := if j<m then cut (j+1) else 1
  let z := (t-a)/(b-a)
  have hab : a<b := by
    by_cases H : j<m
    · simpa [a,b,H] using cut_strict (Nat.lt_succ_self j)
    · simpa [a,b,H] using cut_lt j
  have hba : 0<b-a := sub_pos.mpr hab
  have h0 : 0≤z := div_nonneg (sub_nonneg.mpr h) hba.le
  have h1 : z≤1 := (div_le_one hba).mpr (sub_le_sub_right h' _)
  have E : t=(1-z)*a+z*b := by
    have K : ((t-a)/(b-a))*(b-a)=t-a := div_mul_cancel₀ _ hba.ne'
    change z*(b-a)=t-a at K
    nlinarith only [K]
  refine ⟨h0,h1,?_,?_⟩
  · change shape m t=(1-z)*shape m a+z*shape m b
    rw [shape_on_span m j hj t h h',shape_on_span m j hj a le_rfl hab.le,
      shape_on_span m j hj b hab.le le_rfl,mul_sum,mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    by_cases H:i≤j <;> simp only [H,if_true,if_false] <;> (conv_lhs => rw [E]) <;> ring
  · change affine m t=(1-z)*affine m a+z*affine m b
    unfold affine
    conv_lhs => rw [E]
    ring

theorem best_at_cut (m : ℕ) (j₀ : ℕ) (hj : j₀≤m)
    (hmax : ∀ j≤m,loss m j≤loss m j₀)
    (t : ℝ) (h0 : 0≤t) (h1 : t≤1) :
    shape m t≤loss m j₀*(denominator m*affine m t) := by
  obtain ⟨j,hj',ha,hb⟩:=span_exists m t h0 h1
  obtain ⟨u0,u1,hs,hf⟩ := shape_interpolates m j hj' t ha hb
  let u := (t-cut j)/((if j<m then cut (j+1) else 1)-cut j)
  let b := if j<m then cut (j+1) else 1
  change 0≤u at u0
  change u≤1 at u1
  change shape m t=(1-u)*shape m (cut j)+u*shape m b at hs
  change affine m t=(1-u)*affine m (cut j)+u*affine m b at hf
  have H (i : ℕ) (hi : i≤m) : shape m (cut i)≤loss m j₀*(denominator m*affine m (cut i)) :=
    (div_le_iff₀ (mul_pos (denom_pos _) (affine_pos _ _ (cut_ge _)))).mp (hmax i hi)
  have Hb : shape m b≤loss m j₀*(denominator m*affine m b) := by
    by_cases E : j<m
    · simpa [b,E] using H (j+1) (by omega)
    · have J : shape m 1=0 := by simp [shape]
      unfold b
      rw [if_neg E,J]
      exact mul_nonneg (loss_nonneg _ _) (mul_nonneg (denom_pos _).le (affine_pos _ _ (by norm_num)).le)
  rw [hs,hf]
  have T₁ := mul_le_mul_of_nonneg_left (H j hj') (sub_nonneg.mpr u1)
  have T₂ := mul_le_mul_of_nonneg_left Hb u0
  nlinarith only [T₁,T₂]

#print axioms span_exists
#print axioms shape_interpolates
#print axioms best_at_cut
end
end OrderValue
