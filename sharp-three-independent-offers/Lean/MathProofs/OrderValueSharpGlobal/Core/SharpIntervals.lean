import MathProofs.OrderValueSharpGlobal.Core.LocalIntervalBase
import MathProofs.OrderValueDyadic

namespace SharpIntervals
open OrderValue

def Q : ℤ := 281474976710656
abbrev B := OrderValueDyadic.IB
noncomputable def val (n : ℤ) : ℝ := (n : ℝ)/(Q : ℝ)
def Inside (b : B) (x : ℝ) : Prop := InBounds (val b.lo) (val b.hi) x

def rat (n d : ℤ) : B := ⟨(n*Q)/d,OrderValueDyadic.up (n*Q) d⟩
def add (a b : B) : B := ⟨a.lo+b.lo,a.hi+b.hi⟩
def neg (a : B) : B := ⟨-a.hi,-a.lo⟩
def sub (a b : B) : B := add a (neg b)
def inf (a b : B) : B := ⟨min a.lo b.lo,min a.hi b.hi⟩
def sup (a b : B) : B := ⟨max a.lo b.lo,max a.hi b.hi⟩
def cut (a b : B) : B := ⟨max a.lo b.lo,min a.hi b.hi⟩
def lo4 (a b c d : ℤ) : ℤ := min (min a b) (min c d)
def hi4 (a b c d : ℤ) : ℤ := max (max a b) (max c d)
def mul (a b : B) : B :=
  ⟨lo4 (a.lo*b.lo) (a.lo*b.hi) (a.hi*b.lo) (a.hi*b.hi)/Q,
    OrderValueDyadic.up (hi4 (a.lo*b.lo) (a.lo*b.hi) (a.hi*b.lo) (a.hi*b.hi)) Q⟩

-- Divisor must be strictly positive throughout the box.
def div (a b : B) : B :=
  ⟨lo4 ((a.lo*Q)/b.lo) ((a.lo*Q)/b.hi) ((a.hi*Q)/b.lo) ((a.hi*Q)/b.hi),
   hi4 (OrderValueDyadic.up (a.lo*Q) b.lo) (OrderValueDyadic.up (a.lo*Q) b.hi)
     (OrderValueDyadic.up (a.hi*Q) b.lo) (OrderValueDyadic.up (a.hi*Q) b.hi)⟩

theorem qpos : (0 : ℝ) < Q := by norm_num [Q]
theorem qpos_int : (0 : ℤ) < Q := by decide

theorem val_mon : Monotone val := fun _ _ h =>
  div_le_div_of_nonneg_right (by exact_mod_cast h) qpos.le

theorem val_add (x y : ℤ) : val (x+y) = val x+val y := by simp [val,add_div]
theorem val_neg (x : ℤ) : val (-x) = -val x := by simp [val,neg_div]
theorem val_min (x y : ℤ) : val (min x y) = min (val x) (val y) := by
  rcases le_total x y with h|h
  · rw [min_eq_left h, min_eq_left (val_mon h)]
  · rw [min_eq_right h, min_eq_right (val_mon h)]
theorem val_max (x y : ℤ) : val (max x y) = max (val x) (val y) := by
  rcases le_total x y with h|h
  · rw [max_eq_right h, max_eq_right (val_mon h)]
  · rw [max_eq_left h, max_eq_left (val_mon h)]

theorem contains_rat (n d : ℤ) (hd : 0 < d) : Inside (rat n d) ((n : ℝ)/(d : ℝ)) := by
  have hr : (0 : ℝ) < d := by exact_mod_cast hd
  have hl := (OrderValueDyadic.floor_bounds (n*Q) d hd).1
  have hh := (OrderValueDyadic.up_bounds (n*Q) d hd).1
  constructor
  · apply (div_le_div_iff₀ qpos hr).2
    exact_mod_cast hl
  · apply (div_le_div_iff₀ hr qpos).2
    change (n : ℝ)*(Q : ℝ) ≤ (OrderValueDyadic.up (n*Q) d : ℝ)*(d : ℝ)
    exact_mod_cast hh

theorem add_sound {a b : B} {x y : ℝ} (hx : Inside a x) (hy : Inside b y) :
    Inside (add a b) (x+y) := by
  constructor <;> simp only [add,val_add]
  · exact add_le_add hx.1 hy.1
  · exact add_le_add hx.2 hy.2
theorem neg_sound {a : B} {x : ℝ} (hx : Inside a x) : Inside (neg a) (-x) := by
  constructor <;> simp only [neg,val_neg,neg_le_neg_iff]
  · exact hx.2
  · exact hx.1
theorem sub_sound {a b : B} {x y : ℝ} (hx : Inside a x) (hy : Inside b y) :
    Inside (sub a b) (x-y) := by simpa [sub,sub_eq_add_neg] using add_sound hx (neg_sound hy)
theorem inf_sound {a b : B} {x y : ℝ} (hx : Inside a x) (hy : Inside b y) :
    Inside (inf a b) (min x y) := by
  constructor <;> simp only [inf,val_min]
  · exact min_le_min hx.1 hy.1
  · exact min_le_min hx.2 hy.2
theorem sup_sound {a b : B} {x y : ℝ} (hx : Inside a x) (hy : Inside b y) :
    Inside (sup a b) (max x y) := by
  constructor <;> simp only [sup,val_max]
  · exact max_le_max hx.1 hy.1
  · exact max_le_max hx.2 hy.2
theorem cut_sound {a b : B} {x : ℝ} (hx : Inside a x) (hy : Inside b x) :
    Inside (cut a b) x := by
  constructor <;> simp only [cut,val_min,val_max]
  · exact max_le hx.1 hy.1
  · exact le_min hx.2 hy.2

theorem lo4_bounds (a b c d : ℤ) :
    lo4 a b c d ≤ a ∧ lo4 a b c d ≤ b ∧ lo4 a b c d ≤ c ∧ lo4 a b c d ≤ d := by
  unfold lo4
  exact ⟨(min_le_left _ _).trans (min_le_left _ _),
    (min_le_left _ _).trans (min_le_right _ _),
    (min_le_right _ _).trans (min_le_left _ _),
    (min_le_right _ _).trans (min_le_right _ _)⟩
theorem hi4_bounds (a b c d : ℤ) :
    a ≤ hi4 a b c d ∧ b ≤ hi4 a b c d ∧ c ≤ hi4 a b c d ∧ d ≤ hi4 a b c d := by
  unfold hi4
  exact ⟨(le_max_left _ _).trans (le_max_left _ _),
    (le_max_right _ _).trans (le_max_left _ _),
    (le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans (le_max_right _ _)⟩

theorem mul_corner {l u n m : ℤ} (hl : l ≤ n*m) (hu : n*m ≤ u) :
    InBounds (val (l/Q)) (val (OrderValueDyadic.up u Q)) (val n * val m) := by
  have L := (OrderValueDyadic.floor_bounds l Q qpos_int).1.trans hl
  have U := hu.trans (OrderValueDyadic.up_bounds u Q qpos_int).1
  have LR : ((l/Q : ℤ) : ℝ)*(Q : ℝ) ≤ (n : ℝ)*(m : ℝ) := by exact_mod_cast L
  have UR : (n : ℝ)*(m : ℝ) ≤ ((OrderValueDyadic.up u Q : ℤ) : ℝ)*(Q : ℝ) := by exact_mod_cast U
  have f (z : ℤ) : val z = (z : ℝ)*(Q : ℝ)/((Q : ℝ)*(Q : ℝ)) := by
    unfold val
    field_simp [qpos.ne']
    ring
  have g : val n * val m = (n : ℝ)*(m : ℝ)/((Q : ℝ)*(Q : ℝ)) := by
    simp only [val,div_mul_div_comm]
  have hp := (mul_pos qpos qpos).le
  constructor
  · rw [g,f (l/Q)]; exact div_le_div_of_nonneg_right LR hp
  · rw [g,f (OrderValueDyadic.up u Q)]; exact div_le_div_of_nonneg_right UR hp

theorem mul_sound {a b : B} {x y : ℝ} (hx : Inside a x) (hy : Inside b y) :
    Inside (mul a b) (x*y) := by
  have L := lo4_bounds (a.lo*b.lo) (a.lo*b.hi) (a.hi*b.lo) (a.hi*b.hi)
  have H := hi4_bounds (a.lo*b.lo) (a.lo*b.hi) (a.hi*b.lo) (a.hi*b.hi)
  exact InBounds.mul hx hy (mul_corner L.1 H.1) (mul_corner L.2.1 H.2.1)
    (mul_corner L.2.2.1 H.2.2.1) (mul_corner L.2.2.2 H.2.2.2)

theorem div_corner (n m : ℤ) (hm : 0 < m) :
    InBounds (val ((n*Q)/m)) (val (OrderValueDyadic.up (n*Q) m))
      (val n * (val m)⁻¹) := by
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have eq : val n * (val m)⁻¹ = (n : ℝ)/(m : ℝ) := by
    unfold val
    field_simp [qpos.ne',hmR]
  rw [eq]
  exact contains_rat n m hm

theorem div_sound {a b : B} {x y : ℝ} (hx : Inside a x) (hy : Inside b y)
    (hb : 0 < b.lo) : Inside (div a b) (x/y) := by
  have p : 0 < val b.lo := div_pos (by exact_mod_cast hb) qpos
  have hbh : 0 < b.hi := by
    have q := p.trans_le (hy.1.trans hy.2)
    have r : (0 : ℝ) < b.hi := (div_pos_iff_of_pos_right qpos).mp q
    exact_mod_cast r
  have hh := InBounds.inv hy p
  unfold Inside div
  rw [div_eq_mul_inv]
  simp only
  apply InBounds.mul hx hh
  all_goals
    first
    | exact (div_corner a.lo b.hi hbh).widen (val_mon (lo4_bounds _ _ _ _).2.1) (val_mon (hi4_bounds _ _ _ _).2.1)
    | exact (div_corner a.lo b.lo hb).widen (val_mon (lo4_bounds _ _ _ _).1) (val_mon (hi4_bounds _ _ _ _).1)
    | exact (div_corner a.hi b.hi hbh).widen (val_mon (lo4_bounds _ _ _ _).2.2.2) (val_mon (hi4_bounds _ _ _ _).2.2.2)
    | exact (div_corner a.hi b.lo hb).widen (val_mon (lo4_bounds _ _ _ _).2.2.1) (val_mon (hi4_bounds _ _ _ _).2.2.1)

#print axioms mul_sound
#print axioms div_sound
end SharpIntervals
