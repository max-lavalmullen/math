import MathProofs.OrderValueTreeBridge
import MathProofs.OrderValueRowBridge
import MathProofs.OrderValueTighterCombined

namespace OrderValue
open OrderValueBox OrderValueDyadic
noncomputable section

def CoversTighter (N M : ℤ) : Prop :=
  ∀ b a x y z p u v : ℝ,
    b ∈ Set.Icc 0 1 → a ∈ Set.Icc 0 1 → x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 →
    z ∈ Set.Icc 0 1 → p ∈ Set.Icc 0 1 → u ∈ Set.Icc 0 1 → v ∈ Set.Icc 0 1 →
    ∃ B A X Y Z P U V : IB, DH B b ∧ DH A a ∧ DH X x ∧ DH Y y ∧
      DH Z z ∧ DH P p ∧ DH U u ∧ DH V v ∧ 0 ≤ tightMargin N M B A X Y Z P U V

private theorem dyadic_unit_ratio (a b : ℝ) (ha : 0≤a) (hab : a≤b) :
    ∃ r : ℝ, 0≤r ∧ r≤1 ∧ a=b*r ∧ (b=0 → r=1) := by
  by_cases hb : b=0
  · exact ⟨1,zero_le_one,le_rfl,by linarith,fun _ => rfl⟩
  · have hp := lt_of_le_of_ne (ha.trans hab) (Ne.symm hb)
    refine ⟨a/b, div_nonneg ha hp.le, (div_le_one hp).mpr hab, ?_, by tauto⟩
    rw [mul_comm,div_mul_cancel₀ _ hb]

theorem ordered_normalized_tighter_policy {n m k : ℕ} (X : Law n) (Y : Law m) (Z : Law k)
    (hab : mu X≤mu Y) (hbc : mu Y≤mu Z) (hc : mu Z=1)
        {N M : ℤ} (hN : 0<N) (hM : 0≤M)
    (cover : CoversTighter N M) : (4*(N:ℝ)/(4*(N:ℝ)+(M:ℝ)))*R3 X Y Z ≤ H3 X Y Z := by
  let a := mu X
  let b := mu Y
  have ha0 : 0≤a := mu_nonneg X
  have hb0 : 0≤b := mu_nonneg Y
  have hb1 : b≤1 := hc ▸ hbc
  rcases dyadic_unit_ratio a b ha0 hab with ⟨ka,ka0,ka1,ha,kaZ⟩
  rcases dyadic_unit_ratio (cap X b) a (cap_bounds X b hb0).1 (cap_bounds X b hb0).2.1
    with ⟨kx,kx0,kx1,hx,kxZ⟩
  rcases dyadic_unit_ratio (cap Y a) a (cap_bounds Y a ha0).1 (cap_bounds Y a ha0).2.2
    with ⟨ky,ky0,ky1,hy,kyZ⟩
  rcases dyadic_unit_ratio (cap Z a) a (cap_bounds Z a ha0).1 (cap_bounds Z a ha0).2.2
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
  rcases cover b ka kx ky kz kp ku kv ⟨hb0,hb1⟩ ⟨ka0,ka1⟩ ⟨kx0,kx1⟩
      ⟨ky0,ky1⟩ ⟨kz0,kz1⟩ ⟨kp0,kp1⟩ ⟨ku0,ku1⟩ ⟨kv0,kv1⟩ with
    ⟨B,Ka,Kx,Ky,Kz,Kp,Ku,Kv,hB,hKa,hKx,hKy,hKz,hKp,hKu,hKv,margin⟩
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
  have result := tightEnvelopeBox hN hM hB hKa hKx hKy hKz hKp hKu hKv margin H.symm J.le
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
  exact result (cap_bounds Y 1 one0).2.1 (cap_bounds Z b hb0).2.2
    (cap_bounds X 1 one0).2.1 (cap_bounds Z a ha0).2.2
    (cap_bounds X b hb0).2.1 (cap_bounds Y a ha0).2.2 A D C

#print axioms ordered_normalized_tighter_policy
end
end OrderValue
