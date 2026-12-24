import Mathlib.Tactic
namespace OrderValue
namespace HeterogeneousSure
noncomputable section

/-- Combining the early envelope and rank-deficit estimate bounds the
normalized rank value uniformly near any positive multiple of t. -/
theorem early_rank_normalized (v A r t:ℝ)(rp:0<r)(hrt:r<t)(t1:1<t)(An:0≤A)
    (upper:v≤r/(t-1))(slack:(r+1)/2*(r/(t-1)-v)≤A):
    |v-r/t|≤1/(t-1)+2*A/(r+1):=by
  have tp:0<t:=by linarith
  have tm:0<t-1:=by linarith
  have diff:0≤r/(t-1)-r/t:=by
    apply sub_nonneg.mpr
    apply (div_le_div_iff₀ tp (by linarith)).mpr
    nlinarith
  have diffhi:r/(t-1)-r/t≤1/(t-1):=by
    have E:r/(t-1)-r/t=(r/t)/(t-1):=by field_simp [tp.ne',tm.ne'] <;> ring
    rw [E]
    apply div_le_div_of_nonneg_right _ (by linarith)
    exact (div_le_iff₀ tp).mpr (by linarith)
  have low:r/(t-1)-v≤2*A/(r+1):=by
    apply (le_div_iff₀ (by linarith : 0<r+1)).mpr
    nlinarith only [slack]
  rw [abs_le]
  constructor <;> linarith only [diff,diffhi,low,upper,show 0≤2*A/(r+1) by positivity,show 0≤1/(t-1) from div_nonneg (by norm_num) tm.le]

/-- A late rank bounded by half the horizon has controlled normalized
slope, with the exact slack measured on the entire revealed rank sum. -/
theorem late_rank_normalized (v B m r t:ℝ)(mp:0<m)(rp:0<r)(tp:0<t)(rhalf:r≤m/2)
    (Bn:0≤B)(lower:r/t≤v)
    (slack:(v/r-1/t)*(m*(m+1)-(r-1)*r)/2≤B):
    |v-r/t|≤4*r*B/m^2:=by
  have M:m^2/2≤m*(m+1)-(r-1)*r:=by
    have I:=mul_nonneg (sub_nonneg.mpr rhalf) (show 0≤r+m/2 by positivity)
    nlinarith only [I,mp,rp]
  have vp:0≤v/r-1/t:=by
    apply sub_nonneg.mpr
    apply (le_div_iff₀ rp).mpr
    convert lower using 1
    ring
  have C:=mul_le_mul_of_nonneg_left M vp
  have H:(v/r-1/t)*(m^2/2)≤2*B:=by nlinarith only [C,slack]
  have D:v/r-1/t≤4*B/m^2:=by
    apply (le_div_iff₀ (show 0<m^2 by positivity)).mpr
    nlinarith only [H]
  rw [abs_of_nonneg (sub_nonneg.mpr lower)]
  have E: (v/r-1/t)*r=v-r/t:=by field_simp;ring
  have G:=mul_le_mul_of_nonneg_right D rp.le
  rw [E] at G
  convert G using 1
  ring

#print axioms early_rank_normalized
#print axioms late_rank_normalized
end
end HeterogeneousSure
end OrderValue
