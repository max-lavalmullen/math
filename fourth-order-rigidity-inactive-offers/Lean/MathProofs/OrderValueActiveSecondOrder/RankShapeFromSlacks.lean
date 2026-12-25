import MathProofs.OrderValueActiveSecondOrder.RankShape
import MathProofs.OrderValueActiveSecondOrder.RankShapeNormalized
namespace OrderValue
namespace HeterogeneousSure
open Finset
noncomputable section

set_option maxHeartbeats 1000000 in
theorem rank_shape_from_slacks (g v:ℕ→ℝ)(x:ℝ)(m t:ℕ)(hm:1≤m)(ht:1≤t)(htm:t≤m)(xp:0<x)
    (gc:∀ r:ℕ,1≤r → r≤m → g r≤x)(gv:∀ r:ℕ,1≤r → r≤m → g r≤v r)
    (vn:∀ r:ℕ,1≤r → r≤m → 0≤v r)
    (rank:∀ r s:ℕ,1≤r → r≤s → s≤m → (s:ℝ)*v r≤(r:ℝ)*v s)
    (vt:x≤v t)(pre:∀ r:ℕ,1≤r → r<t → v r<x):
    let A:ℝ:=(m:ℝ)+1-(t:ℝ)/2-(∑ j∈range m,g (j+1))/x
    let B:ℝ:=(∑ j∈range m,v (j+1))/x-((m:ℝ)*((m:ℝ)+1)/(2*(t:ℝ))-((t:ℝ)-1)/2)
    (∀ r:ℕ,1≤r → r<t → |v r/x-(r:ℝ)/(t:ℝ)|≤1/((t:ℝ)-1)+2*A/((r:ℝ)+1)) ∧
    (∀ r:ℕ,t≤r → r≤m → (r:ℝ)≤(m:ℝ)/2 → |v r/x-(r:ℝ)/(t:ℝ)|≤4*(r:ℝ)*B/(m:ℝ)^2):=by
  dsimp only
  let A:ℝ:=(m:ℝ)+1-(t:ℝ)/2-(∑ j∈range m,g (j+1))/x
  let B:ℝ:=(∑ j∈range m,v (j+1))/x-((m:ℝ)*((m:ℝ)+1)/(2*(t:ℝ))-((t:ℝ)-1)/2)
  have tp:0<(t:ℝ):=by exact_mod_cast (show 0<t by omega)
  have mp:0<(m:ℝ):=by exact_mod_cast (show 0<m by omega)
  obtain ⟨U,J⟩:=crossing_rank_sums g v x m t hm ht htm xp.le gc gv vn rank vt (fun r rp rt=>(pre r rp rt).le)
  have An:0≤A:=by
    dsimp [A];apply sub_nonneg.mpr;exact (div_le_iff₀ xp).mpr U
  have Bn:0≤B:=by
    dsimp [B];apply sub_nonneg.mpr;apply (le_div_iff₀ xp).mpr
    have E:((m:ℝ)*((m:ℝ)+1)/(2*(t:ℝ))-((t:ℝ)-1)/2)*x=x/(t:ℝ)*((m:ℝ)*((m:ℝ)+1)-((t:ℝ)-1)*(t:ℝ))/2:=by field_simp <;> ring
    rw [E];exact J
  constructor
  · intro r hr rt
    have rp:0<(r:ℝ):=by exact_mod_cast (show 0<r by omega)
    have rtR:(r:ℝ)<(t:ℝ):=by exact_mod_cast rt
    have t1:1<(t:ℝ):=by exact_mod_cast (show 1<t by omega)
    have tm:0<(t:ℝ)-1:=by linarith
    let h:=t-1
    have hc:(h:ℝ)=(t:ℝ)-1:=by dsimp [h];rw [Nat.cast_sub ht];norm_num
    have H:=rank r h hr (by omega) (by omega)
    have P:=mul_le_mul_of_nonneg_left (pre h (by omega) (by omega)).le rp.le
    rw [hc] at H
    have upper:v r/x≤(r:ℝ)/((t:ℝ)-1):=(div_le_div_iff₀ xp tm).mpr (by nlinarith only [H,P])
    have prele:∀ j:ℕ,1≤j → j<t → v j≤x:=fun j a b=>(pre j a b).le
    have raw:=early_rank_shape g v x m t r hm htm hr rt gc gv rank prele
    have normalized:((r:ℝ)+1)/2*((r:ℝ)/((t:ℝ)-1)-v r/x)≤A:=by
      apply (mul_le_mul_right xp).mp
      have E:((r:ℝ)+1)/2*((r:ℝ)/((t:ℝ)-1)-v r/x)*x=((r:ℝ)+1)/2*((r:ℝ)*x/((t:ℝ)-1)-v r):=by field_simp <;> ring
      have F:A*x=((m:ℝ)+1-(t:ℝ)/2)*x-∑ j∈range m,g (j+1):=by dsimp [A];field_simp <;> ring
      rw [E,F];exact raw
    exact early_rank_normalized (v r/x) A (r:ℝ) (t:ℝ) rp rtR t1 An upper normalized
  · intro r tr rm rhalf
    have rp:0<(r:ℝ):=by exact_mod_cast (show 0<r by omega)
    have H:=rank t r ht tr rm
    have P:=mul_le_mul_of_nonneg_left vt rp.le
    have lower:(r:ℝ)/(t:ℝ)≤v r/x:=(div_le_div_iff₀ tp xp).mpr (by nlinarith only [H,P])
    have raw:=late_rank_shape v x m t r ht tr rm vn rank vt
    have normalized:(v r/x/(r:ℝ)-1/(t:ℝ))*((m:ℝ)*((m:ℝ)+1)-((r:ℝ)-1)*(r:ℝ))/2≤B:=by
      apply (mul_le_mul_right xp).mp
      have E:(v r/x/(r:ℝ)-1/(t:ℝ))*((m:ℝ)*((m:ℝ)+1)-((r:ℝ)-1)*(r:ℝ))/2*x=(v r/(r:ℝ)-x/(t:ℝ))*((m:ℝ)*((m:ℝ)+1)-((r:ℝ)-1)*(r:ℝ))/2:=by field_simp <;> ring
      have F:B*x=(∑ j∈range m,v (j+1))-x*((m:ℝ)*((m:ℝ)+1)/(2*(t:ℝ))-((t:ℝ)-1)/2):=by dsimp [B];field_simp <;> ring
      rw [E,F];exact raw
    exact late_rank_normalized (v r/x) B (m:ℝ) (r:ℝ) (t:ℝ) mp rp tp rhalf Bn lower normalized

#print axioms rank_shape_from_slacks
end
end HeterogeneousSure
end OrderValue
