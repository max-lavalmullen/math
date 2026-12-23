import MathProofs.OrderValueSharpGlobal.Core.HybridCover
import MathProofs.OrderValueSharpGlobal.Core.StabilityBound
import MathProofs.OrderValueSharpGlobal.Core.StrongActualRational
import MathProofs.OrderValueSharpGlobal.Core.DualActualRational
namespace SharpIntervals
open OrderValue OrderValueBox OrderValueDyadic
noncomputable section
theorem hybridCheck_row_bound {C : EightBox} {M : DualMultipliers} {b ka kx ky kz kp ku kv : ℝ}
    (hb : Inside C.b b) (hka : Inside C.ka ka) (hkx : Inside C.kx kx)
    (hky : Inside C.ky ky) (hkz : Inside C.kz kz) (hkp : Inside C.kp kp)
    (hku : Inside C.ku ku) (hkv : Inside C.kv kv) (ok : dualSelectedCheck C M=true ∨ dualSelectedFastCheck C M=true)
    {q1 q2 q3 r1 r2 r3 J1 J2 J3 H1 H2 H3 H R : ℝ}
    (hH : H1+H2+H3=3*H) (hJ : 12*(R-H)≤J1+J2+J3) :
    let a := b*ka
    let ba := b*(1-ka)
    let cb := 1-b
    let ca := 1-a
    let x := a*kx
    let y := a*ky
    let z := a*kz
    let xs := a*(1-kx)
    let ys := max 0 (b-y)
    let zs := max 0 (b-z)
    let xr := ka*kx
    let p := x+kp*min (min xs cb) (xr*cb)
    let u := y+ku*min (min ys ca) (ky*ca)
    let v := z+kv*min (min zs ba) (kz*ba)
    RowHyp a p 1 b u v xs cb xr kp q1 r1 J1 H1 →
    RowHyp b u 1 a p z ys ca ky ku q2 r2 J2 H2 →
    RowHyp 1 v b a x y zs ba kz kv q3 r3 J3 H3 →
    12*(R-H)-((1769950275:ℝ)/10000000000)*(3*H)≤0 := by
  rcases ok with ok | ok
  · exact dualSelectedCheck_row_bound hb hka hkx hky hkz hkp hku hkv ok hH hJ
  · exact dualSelectedFastCheck_row_bound hb hka hkx hky hkz hkp hku hkv ok hH hJ

private theorem raw_unit_ratio_hybrid (a b : ℝ) (ha : 0≤a) (hab : a≤b) :
    ∃ r : ℝ, 0≤r ∧ r≤1 ∧ a=b*r ∧ (b=0 → r=1) := by
  by_cases hb : b=0
  · exact ⟨1,zero_le_one,le_rfl,by linarith,fun _ => rfl⟩
  · have hp := lt_of_le_of_ne (ha.trans hab) (Ne.symm hb)
    refine ⟨a/b, div_nonneg ha hp.le, (div_le_one hp).mpr hab, ?_, by tauto⟩
    rw [mul_comm,div_mul_cancel₀ _ hb]

set_option maxHeartbeats 8000000 in
theorem ordered_normalized_hybrid_stability {n m k : ℕ} (X : Law n) (Y : Law m) (Z : Law k)
    (hab : mu X≤mu Y) (hbc : mu Y≤mu Z) (hc : mu Z=1)
    (cover : ∀ r : Raw, RawUnit r → HybridCovered r) :
    stabilityConclusion X Y Z := by
  let a := mu X
  let b := mu Y
  have ha0 : 0≤a := mu_nonneg X
  have hb0 : 0≤b := mu_nonneg Y
  have hb1 : b≤1 := hc ▸ hbc
  rcases raw_unit_ratio_hybrid a b ha0 hab with ⟨ka,ka0,ka1,ha,kaZ⟩
  rcases raw_unit_ratio_hybrid (cap X b) a (cap_bounds X b hb0).1 (cap_bounds X b hb0).2.1
    with ⟨kx,kx0,kx1,hx,kxZ⟩
  rcases raw_unit_ratio_hybrid (cap Y a) a (cap_bounds Y a ha0).1 (cap_bounds Y a ha0).2.2
    with ⟨ky,ky0,ky1,hy,kyZ⟩
  rcases raw_unit_ratio_hybrid (cap Z a) a (cap_bounds Z a ha0).1 (cap_bounds Z a ha0).2.2
    with ⟨kz,kz0,kz1,hz,kzZ⟩
  have hx' : cap X b=b*(ka*kx) := by rw [hx,ha,mul_assoc]
  have hrX0 (h : b=0) : ka*kx=1 := by rw [kaZ h,kxZ (by linarith only [h,ha0,hab]),one_mul]
  rcases cutoff_representation X b 1 (ka*kx) hb0 hb1 (mul_nonneg ka0 kx0)
      (mul_le_one₀ ka1 kx0 kx1) hx' hrX0 with ⟨kp,q₁,kp0,kp1,q₁0,q₁1,q₁r,q₁g,S₁,hp⟩
  rcases cutoff_representation Y a 1 ky ha0 (hab.trans hb1) ky0 ky1 hy kyZ
    with ⟨ku,q₂,ku0,ku1,q₂0,q₂1,q₂r,q₂g,S₂,hu⟩
  rcases cutoff_representation Z a b kz ha0 hab kz0 kz1 hz kzZ
    with ⟨kv,q₃,kv0,kv1,q₃0,q₃1,q₃r,q₃g,S₃,hv⟩
  have nX : min (mu X) 1-cap X b = a*(1-kx) := by
    have ha1 : mu X ≤ 1 := hab.trans hb1
    rw [min_eq_left ha1,hx]
    change a-a*kx=_
    ring
  have nY : min (mu Y) 1-cap Y a = max 0 (b-a*ky) := by
    rw [min_eq_left hb1]
    have N : 0≤mu Y-cap Y a := sub_nonneg.mpr (cap_bounds Y a ha0).2.1
    rw [max_eq_right (by simpa only [hy] using N),hy]
  have nZ : min (mu Z) b-cap Z a = max 0 (b-a*kz) := by
    rw [hc,min_eq_right hb1]
    have N : 0≤b-cap Z a := sub_nonneg.mpr ((cap_bounds Z a ha0).2.2.trans hab)
    rw [max_eq_right (by simpa only [hz] using N),hz]
  have nB : b-a=b*(1-ka) := by rw [ha]; ring
  rw [nX] at hp q₁g
  rw [nY] at hu q₂g
  rw [nZ,nB] at hv q₃g
  let w₁ := cap Y 1
  let z₁ := cap Z b
  let w₂ := cap X 1
  let z₂ := cap Z a
  let w₃ := cap X b
  let z₃ := cap Y a
  have one0 : (0:ℝ) ≤ 1 := zero_le_one
  rcases single_law_rows X b 1 1 b w₁ z₁ (a*(1-kx)) (1-b) (ka*kx) kp q₁
      hb1 one0 rfl (cap_bounds Y 1 one0).1 (cap_bounds Z b hb0).1
      (cap_bounds Y 1 one0).2.1 (cap_bounds Z b hb0).2.2
      q₁0 q₁1 q₁r q₁g kp0 kp1 S₁ with ⟨r₁,A⟩
  rcases single_law_rows Y a 1 1 a w₂ z₂ (max 0 (b-a*ky)) (1-a) ky ku q₂
      (hab.trans hb1) one0 rfl (cap_bounds X 1 one0).1 (cap_bounds Z a ha0).1
      (cap_bounds X 1 one0).2.1 (cap_bounds Z a ha0).2.2
      q₂0 q₂1 q₂r q₂g ku0 ku1 S₂ with ⟨r₂,D⟩
  rcases single_law_rows Z a b b a w₃ z₃ (max 0 (b-a*kz)) (b*(1-ka)) kz kv q₃
      hab hb0 rfl (cap_bounds X b hb0).1 (cap_bounds Y a ha0).1
      (cap_bounds X b hb0).2.1 (cap_bounds Y a ha0).2.2
      q₃0 q₃1 q₃r q₃g kv0 kv1 S₃ with ⟨r₃,C⟩
  let r : Raw := ⟨b,ka,kx,ky,kz,kp,ku,kv⟩
  have ru : RawUnit r := ⟨⟨hb0,hb1⟩,⟨ka0,ka1⟩,⟨kx0,kx1⟩,⟨ky0,ky1⟩,
    ⟨kz0,kz1⟩,⟨kp0,kp1⟩,⟨ku0,ku1⟩,⟨kv0,kv1⟩⟩
  have rp : Represents r X Y Z := by
    have ma : r.a=a := ha.symm
    have mx : cap X b=r.x := by rw [hx]; unfold Raw.x; rw [ma]
    have my : cap Y a=r.y := by rw [hy]; unfold Raw.y; rw [ma]
    have mz : cap Z a=r.z := by rw [hz]; unfold Raw.z; rw [ma]
    refine ⟨ma.symm,rfl,hc,mx,?_,?_,?_,?_,?_⟩
    · rwa [ma]
    · rwa [ma]
    · unfold Raw.p Raw.dp Raw.cb
      rw [ma,←mx,hp]
    · unfold Raw.u Raw.du Raw.ca
      rw [ma,←my,hu,hy]
    · unfold Raw.v Raw.dv Raw.ba Raw.z
      rw [ma,hv,hz]
  have pair₁ := paired_thresholds Y Z
  have pair₂ := paired_thresholds X Z
  have pair₃ := paired_thresholds X Y
  have PS₁ : min (after Y Z) (after Z Y) = 1+b-max w₁ z₁ ∧
      max (after Y Z) (after Z Y) = 1+b-min w₁ z₁ := by
    simpa only [w₁,z₁,b,hc,add_comm (mu Y)] using pair₁
  have PS₂ : min (after X Z) (after Z X) = 1+a-max w₂ z₂ ∧
      max (after X Z) (after Z X) = 1+a-min w₂ z₂ := by
    simpa only [w₂,z₂,a,hc,add_comm (mu X)] using pair₂
  have PS₃ : min (after X Y) (after Y X) = b+a-max w₃ z₃ ∧
      max (after X Y) (after Y X) = b+a-min w₃ z₃ := by
    simpa only [w₃,z₃,a,b,add_comm (mu X)] using pair₃
  have Mid {i j : ℕ} (L : Law i) (M : Law j) (e f : ℝ)
      (hmin : min (after L M) (after M L) = e)
      (hmax : max (after L M) (after M L) = f) : averageAfter L M=(e+f)/2 := by
    unfold averageAfter
    rw [←hmin,←hmax,min_add_max]
  have H := h3_stops X Y Z
  rw [Mid Y Z _ _ PS₁.1 PS₁.2, Mid X Z _ _ PS₂.1 PS₂.2,
      Mid X Y _ _ PS₃.1 PS₃.2] at H
  have J := r3_gap_tents X Y Z
  rw [PS₁.1, PS₁.2, PS₂.1, PS₂.2, PS₃.1, PS₃.2] at J
  have hh := cover r ru
  rcases hh with hh | ⟨Cbox,M,ins,ok⟩
  swap
  · have result := hybridCheck_row_bound (C:=eightOf Cbox) (M:=M) (b:=b) (ka:=ka)
      (kx:=kx) (ky:=ky) (kz:=kz) (kp:=kp) (ku:=ku) (kv:=kv)
      ins.b ins.ka ins.kx ins.ky ins.kz ins.kp ins.ku ins.kv ok H.symm J.le
      (q1:=q₁) (q2:=q₂) (q3:=q₃) (r1:=r₁) (r2:=r₂) (r3:=r₃)
    dsimp only at result
    rw [←ha] at result
    rw [hx] at hp
    rw [hy] at hu
    rw [hz] at hv
    rw [←hp,←hu,←hv,←hx,←hy,←hz] at result
    rw [←hy] at D
    rw [←hz,hc] at C
    have K := result A D C
    exact stability_of_numeric X Y Z hab hbc hc K
  rcases hh with hh | numeric
  swap
  · exact stability_of_numeric X Y Z hab hbc hc (numeric _ _ _ X Y Z ru rp)
  obtain ⟨Cb,H⟩ := hh
  rcases H with old | ⟨ins,H⟩
  swap
  · rcases H with hr | hs | hd
    · exact stability_of_numeric X Y Z hab hbc hc (strongLeaf_rational_law ins ru rp hr)
    · exact stability_of_analytic ins ru rp hs
    · exact stability_of_numeric X Y Z hab hbc hc (dualLeaf_rational_law ins ru rp hd)
  obtain ⟨hB,hKa,hKx,hKy,hKz,hKp,hKu,hKv,margin⟩ := old
  change DH Cb.b b at hB
  change DH Cb.ka ka at hKa
  change DH Cb.kx kx at hKx
  change DH Cb.ky ky at hKy
  change DH Cb.kz kz at hKz
  change DH Cb.kp kp at hKp
  change DH Cb.ku ku at hKu
  change DH Cb.kv kv at hKv
  have result := tightEnvelopeBox (N:=10000000000) (M:=1769950275)
    (by decide) (by decide) hB hKa hKx hKy hKz hKp hKu hKv margin H.symm J.le
    (q₁:=q₁) (q₂:=q₂) (q₃:=q₃) (r₁:=r₁) (r₂:=r₂) (r₃:=r₃)
  dsimp only at result
  rw [←ha] at result
  -- The algebraic substitutions expose each original cap and mean.
  rw [hx] at hp
  rw [hy] at hu
  rw [hz] at hv
  rw [←hp,←hu,←hv,←hx,←hy,←hz] at result
  rw [←hy] at D
  rw [←hz,hc] at C
  have K := result (cap_bounds Y 1 one0).2.1 (cap_bounds Z b hb0).2.2
    (cap_bounds X 1 one0).2.1 (cap_bounds Z a ha0).2.2
    (cap_bounds X b hb0).2.1 (cap_bounds Y a ha0).2.2 A D C

  have K' : (4*(10000000000:ℝ))*R3 X Y Z ≤ (4*(10000000000:ℝ)+1769950275)*H3 X Y Z := by
    have den : (0:ℝ) < 4*10000000000+1769950275 := by norm_num
    have h : (4*(10000000000:ℝ)*R3 X Y Z)/(4*(10000000000:ℝ)+1769950275) ≤ H3 X Y Z := by
      rw [←div_mul_eq_mul_div]
      exact K
    simpa only [mul_comm (H3 X Y Z)] using (div_le_iff₀ den).mp h
  apply stability_of_numeric X Y Z hab hbc hc
  norm_num
  linarith only [K']

#print axioms ordered_normalized_hybrid_stability
end

end SharpIntervals
