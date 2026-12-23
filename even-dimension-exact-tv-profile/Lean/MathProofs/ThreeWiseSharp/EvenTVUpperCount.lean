import MathProofs.ThreeWiseSharp.EvenTVProductBridges
import MathProofs.ThreeWiseSharp.EvenTVBernoulli

namespace EvenTVBalance
noncomputable section

theorem exp_gap_lower (b p q c : ℝ) (n : ℕ) (hb : 0≤b) (hc : 0≤c)
    (h : c≤p-q) (hB : 1/8≤b^n*Real.exp q) :
    c/8≤b^n*Real.exp p-b^n*Real.exp q := by
  have H := Real.add_one_le_exp (p-q)
  have H₁ : c ≤ Real.exp (p-q)-1 := by linarith only [h,H]
  have hE : b^n*Real.exp q*(Real.exp (p-q)-1)=b^n*Real.exp p-b^n*Real.exp q := by
    rw [Real.exp_sub]
    field_simp [Real.exp_ne_zero q]
    <;> ring
  have hm := mul_le_mul hB H₁ hc (mul_nonneg (pow_nonneg hb _) (Real.exp_nonneg q))
  rw [hE] at hm
  linarith only [hm]

theorem higher_count_dominated (m k : ℕ) (hm : 3≤m) (hk : m<k) (hk' : k<2*m)
    (l : ℝ) (hl : 0≤l) (hf : l≤(((2*m-k:ℕ):ℝ))/(2*m:ℕ)) :
    branchScore (2*m) m l ≤ branchScore (2*m) k l := by
  let n := 2*m
  let d := k-m
  let r := n-k
  let a := 1/(n:ℝ)
  let b := 1-a
  let u := l/b
  let v := l/a
  have hn : 6≤n := by omega
  have hnR : (6:ℝ)≤n := by exact_mod_cast hn
  have hn0 : (0:ℝ)<n := by linarith
  have hmR : (3:ℝ)≤m := by exact_mod_cast hm
  have hm0 : (0:ℝ)<m := by linarith
  have hk0 : 0<k := by omega
  have hr0 : 0<r := by omega
  have hrR : (0:ℝ)<r := by exact_mod_cast hr0
  have hmn : m<n := by omega
  have ha : 0<a := one_div_pos.mpr hn0
  have hb : 0<b := by unfold b a; linarith [(div_le_iff₀ hn0).mpr (show (1:ℝ)≤(1/6)*(n:ℝ) by linarith)]
  have hb1 : b≤1 := by dsimp [b]; linarith
  have hu0 : 0≤u := div_nonneg hl hb.le
  have hv0 : 0≤v := div_nonneg hl ha.le
  have hvR : v≤r := (div_le_iff₀ ha).mpr (by simpa only [a,mul_one_div] using hf)
  have hrn : (2:ℝ)*r≤n-1 := by
    have H : (2:ℝ)*r+1≤n := by exact_mod_cast (show 2*r+1≤n by omega)
    linarith
  have hbN : b*(n:ℝ)=(n:ℝ)-1 := by dsimp [b,a]; field_simp [hn0.ne']
  have h21 : l≤b/2 := by
    have H := (le_div_iff₀ hn0).mp (show l≤(r:ℝ)/(n:ℝ) from hf)
    apply (le_div_iff₀ (show (0:ℝ)<2 by norm_num)).mpr
    apply le_of_mul_le_mul_right _ hn0
    nlinarith only [H,hrn,hbN]
  have hu1 : u≤1/2 := (div_le_iff₀ hb).mpr (by linarith only [h21])
  have hlb : l<b := by linarith
  have hlu : l≤u := by
    apply (le_div_iff₀ hb).mpr
    simpa using mul_le_mul_of_nonneg_left hb1 hl
  have hmd : (1:ℝ)≤d := by exact_mod_cast (show 1≤d by omega)
  have hdm : (d:ℝ)≤m-1 := by
    have H : (d:ℝ)+1≤m := by exact_mod_cast (show d+1≤m by omega)
    linarith
  have hmnR : (n:ℝ)=2*(m:ℝ) := by push_cast [n]; ring
  have hkdR : (k:ℝ)=(m:ℝ)+d := by exact_mod_cast (show k=m+d by omega)
  have hraw := logA_balanced_advantage (m:ℝ) (d:ℝ) u (by linarith) hmd hdm hu0 hu1
  rw [←hmnR,←hkdR] at hraw
  have hAm : expBranchA n l m=physA n m l := expBranchA_eq_physA n m (by omega) hmn l hl hlb
  have hAk : expBranchA n l k=physA n k l := expBranchA_eq_physA n k (by omega) hk' l hl hlb
  have hA8 : 1/8≤physA n k l := by
    rw [physA_normal n k hk'.le hb.ne']
    change (1/8:ℝ)≤b^n*((1-u/k)^k*(1+u/r)^r)
    have hb4 : 1/4≤b^n := uniform_complement_pow_ge_quarter m (by omega)
    have H := mul_le_mul hb4 (normalizedA_ge_half k r hk0 u hu0 hu1) (by norm_num) (pow_nonneg hb.le _)
    norm_num at H ⊢
    exact H
  change b^n*Real.exp (logA n u (m:ℝ))=physA n m l at hAm
  change b^n*Real.exp (logA n u (k:ℝ))=physA n k l at hAk
  have hc : 0≤(d:ℝ)^2*u^2/(3*(m:ℝ)^3) := by positivity
  have hA := exp_gap_lower b (logA n u (m:ℝ)) (logA n u (k:ℝ)) _ n hb.le hc hraw (by rw [hAk]; exact hA8)
  rw [hAm,hAk] at hA
  have hD : l^2≤(d:ℝ)^2*u^2 := by
    have hU := pow_le_pow_left₀ hl hlu 2
    have hD := pow_le_pow_left₀ (show (0:ℝ)≤1 by norm_num) hmd 2
    have H := mul_le_mul_of_nonneg_right hD (sq_nonneg u)
    nlinarith only [hU,H]
  have hAl : l^2/(24*(m:ℝ)^3)≤physA n m l-physA n k l := by
    refine le_trans ?_ hA
    have hden : 0<24*(m:ℝ)^3 := by positivity
    rw [div_div,show (3*(m:ℝ)^3)*8=24*(m:ℝ)^3 by ring]
    exact div_le_div_of_nonneg_right hD hden.le
  have hvM : v≤((n-m:ℕ):ℝ) := hvR.trans (by exact_mod_cast (show r≤n-m by omega))
  have ⟨hBk,_⟩ := normalizedB_bounds k r hk0 hr0 v hv0 hvR
  have ⟨_,hBm⟩ := normalizedB_bounds m (n-m) (by omega) (by omega) v hv0 hvM
  have hBl : physB n m l-physB n k l≤a^n*v^2 := by
    rw [physB_normal n m hmn.le ha.ne',physB_normal n k hk'.le ha.ne']
    change a^n*((1+v/m)^m*(1-v/(n-m:ℕ))^(n-m))-a^n*((1+v/k)^k*(1-v/r)^r)≤_
    have h1 := mul_le_mul_of_nonneg_left hBm (pow_nonneg ha.le n)
    have h2 := mul_le_mul_of_nonneg_left hBk (pow_nonneg ha.le n)
    nlinarith only [h1,h2]
  have hN2 : n=n-2+2 := by omega
  have he : a^n*v^2=l^2/(n:ℝ)^(n-2) := by
    conv_lhs => rw [hN2, pow_add]
    have hmul : a^2*v^2=l^2 := by dsimp [v]; field_simp [ha.ne']
    rw [mul_assoc,hmul]
    simp [a,inv_pow,div_eq_mul_inv,mul_comm]
  have hP : (n:ℝ)^4≤(n:ℝ)^(n-2) := pow_le_pow_right₀ (by linarith) (by omega)
  have hP' : 24*(m:ℝ)^3≤(n:ℝ)^(n-2) := by
    refine le_trans ?_ hP
    rw [hmnR]
    nlinarith only [mul_nonneg (show 0≤(m:ℝ)^3 by positivity) (show 0≤16*(m:ℝ)-24 by linarith)]
  have hchain : physB n m l-physB n k l≤l^2/(24*(m:ℝ)^3) := by
    rw [he] at hBl
    exact hBl.trans (div_le_div_of_nonneg_left (sq_nonneg l) (by positivity) hP')
  rw [branch_def,branch_def]
  linarith only [hchain,hAl]

#print axioms higher_count_dominated
end
end EvenTVBalance
