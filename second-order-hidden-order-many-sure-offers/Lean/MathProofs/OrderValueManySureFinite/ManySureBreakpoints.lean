import MathProofs.OrderValueManySureFinite.ManySureQuantileRatio
namespace ManySure
open Finset
open scoped BigOperators
noncomputable section

def α (j : ℕ) : ℝ := (j:ℝ)/((j:ℝ)+1)
def bp (j : ℕ) (y : ℝ) : ℝ := α j*y/(1+α j*y)

theorem α_nonneg (j : ℕ) : 0≤α j := by unfold α; positivity
theorem α_le_one (j : ℕ) : α j≤1 := (div_le_iff₀ (by positivity : 0<(j:ℝ)+1)).2 (by push_cast; simp)
theorem α_mono : Monotone α := by
  intro i j h
  have H : (i:ℝ)≤j := by exact_mod_cast h
  unfold α
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith
theorem α_succ (j : ℕ) : α (j+1)=((j:ℝ)+1)/weight j := by unfold α weight; push_cast; ring_nf

theorem bp_posden (j : ℕ) (y : ℝ) (hy : 0≤y) : 0<1+α j*y := by
  have h:=mul_nonneg (α_nonneg j) hy
  linarith
theorem bp_nonneg (j : ℕ) (y : ℝ) (hy : 0≤y) : 0≤bp j y := by unfold bp; exact div_nonneg (mul_nonneg (α_nonneg j) hy) (bp_posden j y hy).le
theorem bp_le_y (j : ℕ) (y : ℝ) (hy : 0≤y) : bp j y≤y := by
  unfold bp
  rw [div_le_iff₀ (bp_posden j y hy)]
  have H:=mul_le_mul_of_nonneg_right (α_le_one j) hy
  nlinarith [mul_nonneg (α_nonneg j) (sq_nonneg y)]
theorem bp_mono (y : ℝ) (hy : 0≤y) : Monotone (fun j=>bp j y) := by
  intro i j h
  unfold bp
  rw [div_le_div_iff₀ (bp_posden i y hy) (bp_posden j y hy)]
  have H:=mul_le_mul_of_nonneg_right (α_mono h) hy
  nlinarith
@[simp] theorem bp_zero (y : ℝ) : bp 0 y=0 := by simp [bp,α]

theorem hingeRaw_nonneg_iff (j : ℕ) (x y : ℝ) (hy : 0≤y) :
    0≤hingeRaw j x y ↔ bp (j+1) y≤x := by
  unfold bp hingeRaw
  rw [α_succ,div_le_iff₀]
  · ring_nf
    constructor <;> intro H <;> linarith
  · rw [←α_succ];exact bp_posden _ _ hy

theorem hingeRaw_nonpos_iff (j : ℕ) (x y : ℝ) (hy : 0≤y) :
    hingeRaw j x y≤0 ↔ x≤bp (j+1) y := by
  unfold bp hingeRaw
  rw [α_succ,le_div_iff₀]
  · ring_nf
    constructor <;> intro H <;> linarith
  · rw [←α_succ];exact bp_posden _ _ hy

theorem hingeRaw_right_nonneg (j : ℕ) (x y : ℝ) (hx : 0≤x) (hxy : x≤y) (hy : y≤1) :
    0≤hingeRaw j y x := by
  have A:=mul_le_mul_of_nonneg_right (α_le_one (j+1)) (mul_nonneg (sub_nonneg.mpr hy) hx)
  rw [one_mul] at A
  unfold hingeRaw
  rw [←α_succ]
  nlinarith [mul_nonneg hx (hx.trans hxy)]

theorem raw_interp_left (j : ℕ) (u v t y : ℝ) :
  hingeRaw j ((1-t)*u+t*v) y=(1-t)*hingeRaw j u y+t*hingeRaw j v y := by
  unfold hingeRaw; ring
theorem raw_interp_right (j : ℕ) (u v t y : ℝ) :
  hingeRaw j y ((1-t)*u+t*v)=(1-t)*hingeRaw j y u+t*hingeRaw j y v := by
  unfold hingeRaw; ring

theorem max_interp (u v t : ℝ) (ht0 : 0≤t) (ht1 : t≤1)
    (same : (0≤u ∧ 0≤v) ∨ (u≤0 ∧ v≤0)) :
    max 0 ((1-t)*u+t*v)=(1-t)*max 0 u+t*max 0 v := by
  rcases same with ⟨hu,hv⟩|⟨hu,hv⟩
  · rw [max_eq_right hu,max_eq_right hv,max_eq_right (add_nonneg (mul_nonneg (sub_nonneg.mpr ht1) hu) (mul_nonneg ht0 hv))]
  · have H : (1-t)*u+t*v≤0 :=
      add_nonpos (mul_nonpos_of_nonneg_of_nonpos (by linarith) hu) (mul_nonpos_of_nonneg_of_nonpos ht0 hv)
    rw [max_eq_left hu,max_eq_left hv,max_eq_left H];ring

theorem raw_dif_same (j r : ℕ) (u v y : ℝ) (hu : 0≤u) (hv : 0≤v)
    (hu' : u≤1) (hv' : v≤1) (hy : 0≤y) :
    (0≤hingeRaw j u y-hingeRaw r u y ∧ 0≤hingeRaw j v y-hingeRaw r v y) ∨
    (hingeRaw j u y-hingeRaw r u y≤0 ∧ hingeRaw j v y-hingeRaw r v y≤0) := by
  rcases le_total j r with H|H
  · left
    exact ⟨sub_nonneg.mpr (hingeRaw_antitone u y hu' hy H),sub_nonneg.mpr (hingeRaw_antitone v y hv' hy H)⟩
  · right
    exact ⟨sub_nonpos.mpr (hingeRaw_antitone u y hu' hy H),sub_nonpos.mpr (hingeRaw_antitone v y hv' hy H)⟩

theorem exists_interval (n : ℕ) (x y : ℝ) (hx : 0≤x) (hy : 0≤y) (h : x≤bp (n+1) y) :
    ∃ l≤n,bp l y≤x ∧ x≤bp (l+1) y := by
  induction n with
  | zero => exact ⟨0,le_rfl,by simpa using hx,h⟩
  | succ n ih =>
    rcases le_total x (bp (n+1) y) with q|q
    · obtain ⟨l,hl,a,b⟩:=ih q
      exact ⟨l,hl.trans (Nat.le_succ _),a,b⟩
    · exact ⟨n+1,le_rfl,q,h⟩

/-- All the five hinge terms are affine on a segment bracketed by adjacent
breakpoints before the common quantile, or on its final positive branch. -/
theorem hinge_interp_segment (m r : ℕ) (u v t y : ℝ)
    (hu : 0≤u) (huv : u≤v) (hv : v≤y) (hy1 : y≤1) (ht0 : 0≤t) (ht1 : t≤1)
    (regime : (∃ l≤r,u=bp l y ∧ v=bp (l+1) y) ∨ (bp (r+1) y≤u)) :
    let x:=(1-t)*u+t*v
    let a (z : ℝ):=hinge r z y
    let b (z : ℝ):=hinge r y z
    a x=(1-t)*a u+t*a v ∧ b x=(1-t)*b u+t*b v ∧
    (∀ j, max 0 (hingeRaw j x y-a x) =
      (1-t)*max 0 (hingeRaw j u y-a u)+t*max 0 (hingeRaw j v y-a v)) ∧
    (∀ j, max 0 (hingeRaw j y x-b x) =
      (1-t)*max 0 (hingeRaw j y u-b u)+t*max 0 (hingeRaw j y v-b v)) := by
  dsimp only
  let x:=(1-t)*u+t*v
  let a (z : ℝ):=hinge r z y
  let b (z : ℝ):=hinge r y z
  change a x=(1-t)*a u+t*a v ∧ b x=(1-t)*b u+t*b v ∧ _ ∧ _
  have hx1 : u≤x := by dsimp [x];nlinarith [mul_nonneg ht0 (sub_nonneg.mpr huv)]
  have hx2 : x≤v := by dsimp [x];nlinarith [mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr huv)]
  have hy0:=hu.trans (huv.trans hv)
  have EB (z : ℝ) (hz0 : 0≤z) (hz1 : z≤y) : b z=hingeRaw r y z := max_eq_right (hingeRaw_right_nonneg r z y hz0 hz1 hy1)
  have bu:=EB u hu (huv.trans hv)
  have bv:=EB v (hu.trans huv) hv
  have bx:=EB x (hu.trans hx1) (hx2.trans hv)
  have bi : b x=(1-t)*b u+t*b v := by rw [bu,bv,bx];exact raw_interp_right r u v t y
  have bpen (j : ℕ) : max 0 (hingeRaw j y x-b x)=
      (1-t)*max 0 (hingeRaw j y u-b u)+t*max 0 (hingeRaw j y v-b v) := by
    have H : hingeRaw j y x-b x=(1-t)*(hingeRaw j y u-b u)+t*(hingeRaw j y v-b v) := by
      rw [bi,raw_interp_right j u v t y];ring
    rw [H]
    apply max_interp _ _ _ ht0 ht1
    rw [bu,bv]
    rcases le_total j r with z|z
    · exact Or.inl ⟨sub_nonneg.mpr (hingeRaw_antitone y u hy1 hu z),
        sub_nonneg.mpr (hingeRaw_antitone y v hy1 (hu.trans huv) z)⟩
    · exact Or.inr ⟨sub_nonpos.mpr (hingeRaw_antitone y u hy1 hu z),
        sub_nonpos.mpr (hingeRaw_antitone y v hy1 (hu.trans huv) z)⟩
  rcases regime with ⟨l,hl,eu,ev⟩|hz
  · have bound : v≤bp (r+1) y := by rw [ev];exact bp_mono y hy0 (Nat.succ_le_succ hl)
    have EA (z : ℝ) (hz : z≤v) : a z=0 :=
      max_eq_left ((hingeRaw_nonpos_iff r z y hy0).2 (hz.trans bound))
    have au:=EA u huv;have av:=EA v le_rfl;have ax:=EA x hx2
    have ai : a x=(1-t)*a u+t*a v := by rw [au,av,ax];ring
    refine ⟨ai,bi,?_,bpen⟩
    intro j
    change max 0 (hingeRaw j x y-a x) = (1-t)*max 0 (hingeRaw j u y-a u)+t*max 0 (hingeRaw j v y-a v)
    rw [au,av,ax,sub_zero,sub_zero,sub_zero,raw_interp_left j u v t y]
    apply max_interp _ _ _ ht0 ht1
    by_cases hj : j+1≤l
    · left
      have A : bp (j+1) y≤u := eu ▸ bp_mono y hy0 hj
      exact ⟨(hingeRaw_nonneg_iff j u y hy0).2 A,(hingeRaw_nonneg_iff j v y hy0).2 (A.trans huv)⟩
    · right
      have A : v≤bp (j+1) y := ev ▸ bp_mono y hy0 (by omega)
      exact ⟨(hingeRaw_nonpos_iff j u y hy0).2 (huv.trans A),(hingeRaw_nonpos_iff j v y hy0).2 A⟩
  · have EA (z : ℝ) (h : u≤z) : a z=hingeRaw r z y :=
      max_eq_right ((hingeRaw_nonneg_iff r z y hy0).2 (hz.trans h))
    have au:=EA u le_rfl;have av:=EA v huv;have ax:=EA x hx1
    have ai : a x=(1-t)*a u+t*a v := by rw [au,av,ax];exact raw_interp_left r u v t y
    refine ⟨ai,bi,?_,bpen⟩
    intro j
    change max 0 (hingeRaw j x y-a x) = (1-t)*max 0 (hingeRaw j u y-a u)+t*max 0 (hingeRaw j v y-a v)
    have H : hingeRaw j x y-a x=(1-t)*(hingeRaw j u y-a u)+t*(hingeRaw j v y-a v) := by
      rw [ai,raw_interp_left j u v t y];ring
    rw [H]
    apply max_interp _ _ _ ht0 ht1
    rw [au,av]
    exact raw_dif_same j r u v y hu (hu.trans huv) (huv.trans (hv.trans hy1)) (hv.trans hy1) hy0

#print axioms hinge_interp_segment
#print axioms exists_interval
end
end ManySure
