import MathProofs.OrderValueShape

namespace OrderValue
open scoped BigOperators
open Finset
noncomputable section

theorem likelihood_lower_scalar {n : ℕ} (X : Law n) (a b : ℝ) (m : ℕ)
    (ha : 0≤a) (hab : a≤b) (hA : yLow X a≤b) (hB : b≤yHigh X a)
    (hB0 : yLow X a<yHigh X a) :
    let A := yLow X a
    let B := yHigh X a
    let d := B-A
    let x := b-A
    d*affine m (x/d)≤revealedFamily X a b m := by
  let A := yLow X a
  let B := yHigh X a
  let C := stop X b
  let M := mu X
  let d := B-A
  let x := b-A
  have hAa : a≤A := le_max_left _ _
  have hAm : M≤A := le_max_right _ _
  have hA0 : 0≤A := ha.trans hAa
  have hd : 0<d := sub_pos.mpr hB0
  have hx : 0≤x := sub_nonneg.mpr hA
  have hxd : x≤d := by dsimp [x,d]; linarith
  have hBA : B≤2*A := by
    have H := stop_le_mean_plus X a ha
    change B≤M+a at H
    linarith only [H,hAa,hAm]
  have hda : d≤A := by dsimp [d]; linarith
  have hAct : 0<A := hd.trans_le hda
  have hBC : B≤C := stop_mono X hab
  have hP := put_scale X a b ha hab
  change b*(B-M)≤a*(C-M) at hP
  have E₁ := mul_nonneg (sub_nonneg.mpr hAa) (sub_nonneg.mpr hBC)
  have E₂ : x≤b-a := by dsimp [x]; linarith
  have E₃ : d≤B-M := by dsimp [d]; linarith
  have E₄ := mul_le_mul E₂ E₃ hd.le (sub_nonneg.mpr hab)
  have hL : x*d≤A*(C-B) := by nlinarith only [hP,E₁,E₄]
  have hC : 2*d+x≤C := by
    apply le_of_mul_le_mul_left _ hAct
    have H := mul_nonneg (sub_nonneg.mpr hda) (sub_nonneg.mpr (hxd.trans hda))
    dsimp [x,d] at H hL ⊢
    nlinarith only [H,hL]
  have hb' : d+x≤b := by dsimp [d,x] at hda ⊢; linarith
  have hB' : 2*d≤B := by dsimp [d] at hda ⊢; linarith
  have hm : (0:ℝ)≤m := by positivity
  have hm2 : (0:ℝ)<((m+2:ℕ):ℝ) := by positivity
  have hE : ((m+2:ℕ):ℝ)=(m:ℝ)+2 := by push_cast; ring
  change d*affine m (x/d)≤revealedFamily X a b m
  rw [family_revealed_central X a b m hA hB]
  change d*affine m (x/d)≤C/2+(b+(m:ℝ)*B/2)/((m+2:ℕ):ℝ)
  have H : (d+x+(m:ℝ)*d)/((m+2:ℕ):ℝ)≤(b+(m:ℝ)*B/2)/((m+2:ℕ):ℝ) := by
    apply div_le_div_of_nonneg_right _ hm2.le
    have T := mul_le_mul_of_nonneg_left hB' hm
    nlinarith only [hb',T]
  have J : d*affine m (x/d)=(2*d+x)/2+(d+x+(m:ℝ)*d)/((m+2:ℕ):ℝ) := by
    unfold affine
    field_simp [hd.ne',hm2.ne']
    <;> push_cast
    <;> ring
  rw [J]
  linarith only [H,hC]

theorem normalize_family_gap {n : ℕ} (X : Law n) (a b : ℝ) (m : ℕ)
    (hA : yLow X a≤b) (hB : b≤yHigh X a) (hB0 : yLow X a<yHigh X a) :
    let d := yHigh X a-yLow X a
    let x := b-yLow X a
    revealedFamily X a b m-hiddenFamily X a b m=d*shape m (x/d)/denominator m := by
  let d := yHigh X a-yLow X a
  let x := b-yLow X a
  have hd : 0<d := sub_pos.mpr hB0
  have hx : 0≤x := sub_nonneg.mpr hA
  have hX : d*(x/d)=x := by rw [←mul_div_assoc,mul_div_cancel_left₀ _ hd.ne']
  rw [family_gap X a b m hA hB]
  have E0 : yHigh X a-b=d-x := by dsimp [d,x]; ring
  rw [E0]
  change (∑ r∈range (m+1),min x ((r:ℝ)*(d-x)))/denominator m=
    d*shape m (x/d)/denominator m
  congr 1
  unfold shape
  rw [mul_sum]
  apply sum_congr rfl
  intro r hr
  have E : d*((r:ℝ)*(1-x/d))=(r:ℝ)*(d-x) := by nlinarith only [congrArg (fun q : ℝ=>(r:ℝ)*q) hX]
  rcases le_total (x/d) ((r:ℝ)*(1-x/d)) with h|h
  · have Q := mul_le_mul_of_nonneg_left h hd.le
    rw [hX,E] at Q
    rw [min_eq_left h,hX,min_eq_left Q]
  · have Q := mul_le_mul_of_nonneg_left h hd.le
    rw [hX,E] at Q
    rw [min_eq_right h,E,min_eq_right Q]

theorem revealed_family_nonneg {n : ℕ} (X : Law n) (a b : ℝ) (m : ℕ) (hb : 0≤b) :
    0≤revealedFamily X a b m := by
  have hb' : 0≤stop X b := hb.trans (stop_ge_level X b)
  have hR : 0≤∑ i∈range (m+1),revealTerm X a b i := by
    apply sum_nonneg
    intro r _
    by_cases H : r=0
    · rw [revealTerm,if_pos H]; exact hb.trans (le_max_left _ _)
    · rw [revealTerm,if_neg H]
      exact add_nonneg (hb.trans (le_max_left _ _))
        (mul_nonneg (by positivity) (hb.trans (le_max_left _ _)))
  exact add_nonneg (div_nonneg hb' (by norm_num)) (div_nonneg hR (denom_pos _).le)

theorem family_bound (m j : ℕ) (hj : j≤m) (hmax : ∀ i≤m,loss m i≤loss m j)
    {n : ℕ} (X : Law n) (a b : ℝ) (ha : 0≤a) (hab : a≤b) :
    (1-loss m j)*revealedFamily X a b m≤hiddenFamily X a b m := by
  have hR := revealed_family_nonneg X a b m (ha.trans hab)
  have hK := loss_nonneg m j
  have Z := mul_nonneg hK hR
  by_cases HA : yLow X a≤b
  · by_cases HB : b≤yHigh X a
    · have E : yLow X a≤yHigh X a := HA.trans HB
      rcases eq_or_lt_of_le E with Eq|L
      · rw [outside_no_gap X a b m (Or.inr (Eq ▸ HA))]
        have Q : 0≤hiddenFamily X a b m := (outside_no_gap X a b m (Or.inr (Eq ▸ HA))) ▸ hR
        nlinarith only [mul_nonneg hK Q]
      · let d := yHigh X a-yLow X a
        let x := b-yLow X a
        let t := x/d
        have hd : 0<d := sub_pos.mpr L
        have h0 : 0≤t := div_nonneg (sub_nonneg.mpr HA) hd.le
        have h1 : t≤1 := (div_le_one hd).mpr (sub_le_sub_right HB _)
        have G := normalize_family_gap X a b m HA HB L
        change revealedFamily X a b m-hiddenFamily X a b m=d*shape m t/denominator m at G
        have F := likelihood_lower_scalar X a b m ha hab HA HB L
        change d*affine m t≤revealedFamily X a b m at F
        have H := best_at_cut m j hj hmax t h0 h1
        have H' := mul_le_mul_of_nonneg_left H hd.le
        have W : d*shape m t/denominator m≤loss m j*(d*affine m t) := by
          apply (div_le_iff₀ (denom_pos _)).mpr
          nlinarith only [H']
        have Q := W.trans (mul_le_mul_of_nonneg_left F hK)
        nlinarith only [G,Q]
    · have H:=outside_no_gap X a b m (Or.inr (le_of_not_ge HB))
      rw [←H]; nlinarith only [Z]
  · have H := outside_no_gap X a b m (Or.inl (le_of_not_ge HA))
    rw [←H]; nlinarith only [Z]

theorem shape_at_cut (m j : ℕ) (hj : j≤m) :
    shape m (cut j)=(j:ℝ)*(2*(m:ℝ)-(j:ℝ)+1)/(2*((j+1:ℕ):ℝ)) := by
  let P := range (j+1)
  let S := range (m+1)
  let t := cut j
  have hP : P⊆S := by
    intro x hx
    exact mem_range.mpr (by have H := mem_range.mp hx; omega)
  have hT : t≤(if j<m then cut (j+1) else 1) := by
    by_cases E:j<m
    · simpa [E,t] using (cut_mono (Nat.le_succ j))
    · simpa [E,t] using (cut_lt j).le
  have H := shape_on_span m j hj t le_rfl hT
  change shape m t=(∑ r∈S,if r≤j then (r:ℝ)*(1-t) else t) at H
  rw [H,←sum_sdiff (f:=fun r=>if r≤j then (r:ℝ)*(1-t) else t) hP]
  have E₁ : (∑ r∈P,(if r≤j then (r:ℝ)*(1-t) else t))=
      (j:ℝ)*((j:ℝ)+1)/2*(1-t) := by
    rw [show (∑ r∈P,(if r≤j then (r:ℝ)*(1-t) else t))=∑ r∈P,(r:ℝ)*(1-t) from
      sum_congr rfl fun i hi=>if_pos (by have H := mem_range.mp hi; omega),←sum_mul]
    rw [sum_naturals]
  have E₂ : (∑ r∈S\P,(if r≤j then (r:ℝ)*(1-t) else t))=((m-j:ℕ):ℝ)*t := by
    rw [show (∑ r∈S\P,(if r≤j then (r:ℝ)*(1-t) else t))=∑ r∈S\P,t from
      sum_congr rfl fun i hi=>if_neg (fun E=>(mem_sdiff.mp hi).2 (mem_range.mpr (by omega)))]
    rw [sum_const,nsmul_eq_mul,card_sdiff hP]
    simp [S,P,show m+1-(j+1)=m-j by omega]
  rw [E₂,E₁]
  unfold t cut
  rw [Nat.cast_sub hj]
  have H : ((j+1:ℕ):ℝ)≠0 := by positivity
  field_simp [H]
  push_cast
  ring

theorem loss_closed (m j : ℕ) (hj : j≤m) :
    loss m j = (j:ℝ)*(2*(m:ℝ)-(j:ℝ)+1)/
      (((m+1:ℕ):ℝ)*((5*(m:ℝ)+10)*(j:ℝ)+4*(m:ℝ)+6)) := by
  unfold loss denominator affine
  rw [shape_at_cut m j hj]
  unfold cut
  have H : ((j+1:ℕ):ℝ)≠0 := by positivity
  have J : ((m+1:ℕ):ℝ)≠0 := by positivity
  have P : ((m+2:ℕ):ℝ)≠0 := by positivity
  have Q : (5*(m:ℝ)+10)*(j:ℝ)+4*(m:ℝ)+6≠0 := by positivity
  have T : ((m:ℝ)+1)≠0 := by positivity
  have S : ((j:ℝ)+1)≠0 := by positivity
  field_simp [H,J,P,Q,T,S]
  push_cast
  ring

#print axioms family_bound
#print axioms shape_at_cut
#print axioms loss_closed
end
end OrderValue
