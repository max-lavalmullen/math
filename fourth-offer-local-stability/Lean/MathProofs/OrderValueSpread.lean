import MathProofs.OrderValueCounterexample

namespace OrderValue
open scoped BigOperators
open Finset
noncomputable section

theorem cap_spread (a b c x y z p u v : ℝ)
    (ha : 0≤a) (hab : a≤b) (hbc : b≤c)
    (hx : 0≤x) (hy : 0≤y) (hz : 0≤z)
    (hxa : x≤a) (hya : y≤a) (hza : z≤a)
    (hpa : p≤a) (hub : u≤b) (hvb : v≤b)
    (hxp : x≤p) (hyu : y≤u) (hzv : z≤v)
    (hpx : p-x≤c-b) (huy : u-y≤c-a) (hvz : v-z≤b-a) :
    4*(|x-y|+|p-z|+|u-v|)≤4*(a+b+c)-(x+y+z+p+u+v) := by
  by_cases H₁ : 0≤x-y <;> by_cases H₂ : 0≤p-z <;> by_cases H₃ : 0≤u-v
  all_goals first | rw [abs_of_nonneg H₁] | rw [abs_of_neg (lt_of_not_ge H₁)]
  all_goals first | rw [abs_of_nonneg H₂] | rw [abs_of_neg (lt_of_not_ge H₂)]
  all_goals first | rw [abs_of_nonneg H₃] | rw [abs_of_neg (lt_of_not_ge H₃)]
  all_goals linarith only [ha,hab,hbc,hx,hy,hz,hxa,hya,hza,hpa,hub,hvb,hxp,hyu,hzv,hpx,huy,hvz]

def cap {n : ℕ} (X : Law n) (a : ℝ) := mu X+a-stop X a

theorem cap_bounds {n : ℕ} (X : Law n) (a : ℝ) (ha : 0≤a) :
    0≤cap X a ∧ cap X a≤mu X ∧ cap X a≤a := by
  unfold cap
  exact ⟨by linarith only [stop_le_mean_plus X a ha],by linarith only [stop_ge_level X a],
    by linarith only [stop_ge_mu X a]⟩

theorem cap_steps {n : ℕ} (X : Law n) (a b : ℝ) (h : a≤b) :
    cap X a≤cap X b ∧ cap X b-cap X a≤b-a := by
  have point (i : Fin n) : max (X.x i) a ≤ max (X.x i) b ∧
      max (X.x i) b ≤ max (X.x i) a+(b-a) := by
    refine ⟨max_le_max le_rfl h,max_le ?_ ?_⟩
    · linarith only [h,le_max_left (X.x i) a]
    · linarith only [le_max_right (X.x i) a]
  have A : stop X a≤stop X b := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (point i).1 (X.pp i)
  have B : stop X b≤∑ i, X.p i*(max (X.x i) a+(b-a)) :=
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (point i).2 (X.pp i)
  simp only [mul_add,sum_add_distrib,←sum_mul,X.mass,one_mul] at B
  unfold cap stop at *
  exact ⟨by linarith only [B],by linarith only [A]⟩

theorem abs_sub_max_tent (x a b : ℝ) :
    2*(max x a+max x b-2*max x ((a+b)/2))≤|a-b| := by
  wlog h : a≤b generalizing a b
  · simpa only [add_comm,abs_sub_comm] using this b a (le_of_not_ge h)
  rw [abs_of_nonpos (sub_nonpos.mpr h)]
  have H : a≤(a+b)/2 := by linarith
  rcases le_total x ((a+b)/2) with q|q
  · rw [max_eq_right q,max_eq_right (by linarith only [h,q] : x≤b)]
    have J : max x a≤(a+b)/2 := max_le q H
    linarith only [J]
  · rw [max_eq_left q,max_eq_left (H.trans q)]
    have J : max x b≤x+(b-a)/2 := by
      apply max_le <;> linarith only [h,q]
    linarith only [J]

theorem tent_stop {n : ℕ} (X : Law n) (a b : ℝ) :
    2*(stop X a+stop X b-2*stop X ((a+b)/2))≤|a-b| := by
  have H := sum_le_sum (s:=univ) fun (i : Fin n) _ =>
    mul_le_mul_of_nonneg_left (abs_sub_max_tent (X.x i) a b) (X.pp i)
  simp only [mul_sub,mul_add,mul_left_comm,sum_sub_distrib,sum_add_distrib,←mul_sum,←sum_mul,X.mass,one_mul] at H
  unfold stop
  linarith only [H]

def spread {n m k : ℕ} (X : Law n) (Y : Law m) (Z : Law k) :=
    |after X Y-after Y X|+|after Z X-after X Z|+|after Y Z-after Z Y|

def pairtotal {n m k : ℕ} (X : Law n) (Y : Law m) (Z : Law k) :=
    after X Y+after Y X+after Z X+after X Z+after Y Z+after Z Y

theorem spread_ordered {n m k : ℕ} (X : Law n) (Y : Law m) (Z : Law k)
    (hXY : mu X≤mu Y) (hYZ : mu Y≤mu Z) :
    4*spread X Y Z≤pairtotal X Y Z := by
  have A := mu_nonneg X
  have B := mu_nonneg Y
  have C := mu_nonneg Z
  obtain ⟨h₁,h₂,-⟩ := cap_bounds X (mu Y) B
  obtain ⟨h₃,-,h₄⟩ := cap_bounds Y (mu X) A
  obtain ⟨h₅,-,h₆⟩ := cap_bounds Z (mu X) A
  obtain ⟨-,h₇,-⟩ := cap_bounds X (mu Z) C
  obtain ⟨-,h₈,-⟩ := cap_bounds Y (mu Z) C
  obtain ⟨-,-,h₉⟩ := cap_bounds Z (mu Y) B
  obtain ⟨J₁,J₂⟩ := cap_steps X _ _ hYZ
  obtain ⟨J₃,J₄⟩ := cap_steps Y _ _ (hXY.trans hYZ)
  obtain ⟨J₅,J₆⟩ := cap_steps Z _ _ hXY
  have H := cap_spread _ _ _ _ _ _ _ _ _ A hXY hYZ h₁ h₃ h₅ h₂ h₄ h₆ h₇ h₈ h₉ J₁ J₃ J₅ J₂ J₄ J₆
  unfold cap at H
  unfold spread pairtotal after
  rw [show mu X + mu Y - stop X (mu Y) - (mu Y + mu X - stop Y (mu X)) =
    stop Y (mu X)-stop X (mu Y) by ring,
    show mu X + mu Z - stop X (mu Z) - (mu Z + mu X - stop Z (mu X)) =
    stop Z (mu X)-stop X (mu Z) by ring,
    show mu Y + mu Z - stop Y (mu Z) - (mu Z + mu Y - stop Z (mu Y)) =
    stop Z (mu Y)-stop Y (mu Z) by ring,
    abs_sub_comm (stop Y (mu X)) (stop X (mu Y)),
    abs_sub_comm (stop Z (mu Y)) (stop Y (mu Z))] at H
  linarith only [H]

theorem spread_symmetry {n m k : ℕ} (X : Law n) (Y : Law m) (Z : Law k) :
    spread X Y Z=spread Y X Z ∧ spread X Y Z=spread Y Z X := by
  unfold spread
  constructor
  · rw [abs_sub_comm (after Y X) (after X Y),abs_sub_comm (after Z Y) (after Y Z),
      abs_sub_comm (after X Z) (after Z X)]
    ring
  · ring

theorem pairtotal_symmetry {n m k : ℕ} (X : Law n) (Y : Law m) (Z : Law k) :
    pairtotal X Y Z=pairtotal Y X Z ∧ pairtotal X Y Z=pairtotal Y Z X := by
  unfold pairtotal
  constructor <;> ring

theorem spread_bound {n m k : ℕ} (X : Law n) (Y : Law m) (Z : Law k) :
    4*spread X Y Z≤pairtotal X Y Z := by
  have SW := (spread_symmetry X Y Z).1
  have WP := (pairtotal_symmetry X Y Z).1
  have R := (spread_symmetry X Y Z).2
  have RP := (pairtotal_symmetry X Y Z).2
  have S := (spread_symmetry Y Z X).2
  have SP := (pairtotal_symmetry Y Z X).2
  have T := (spread_symmetry Y Z X).1
  have TP := (pairtotal_symmetry Y Z X).1
  have U := (spread_symmetry Z X Y).1
  have UP := (pairtotal_symmetry Z X Y).1
  rcases le_total (mu X) (mu Y) with A|A
  · rcases le_total (mu Y) (mu Z) with B|B
    · exact spread_ordered X Y Z A B
    · rcases le_total (mu X) (mu Z) with C|C
      · rw [R,RP,S,SP,U,UP]
        exact spread_ordered X Z Y C B
      · rw [R,RP,S,SP]
        exact spread_ordered Z X Y C A
  · rcases le_total (mu X) (mu Z) with B|B
    · rw [SW,WP]
      exact spread_ordered Y X Z A B
    · rcases le_total (mu Y) (mu Z) with C|C
      · rw [R,RP]
        exact spread_ordered Y Z X C B
      · rw [R,RP,T,TP]
        exact spread_ordered Z Y X C A

theorem global_three_seven_eighths {n m k : ℕ} (X : Law n) (Y : Law m) (Z : Law k) :
    (7/8:ℝ)*R3 X Y Z≤H3 X Y Z := by
  have H := spread_bound X Y Z
  unfold pairtotal spread at H
  have A := tent_stop X (after Y Z) (after Z Y)
  have B := tent_stop Y (after Z X) (after X Z)
  have C := tent_stop Z (after X Y) (after Y X)
  unfold R3 H3 averageAfter
  linarith only [H,A,B,C,
    stop_ge_level X (after Y Z),stop_ge_level X (after Z Y),
    stop_ge_level Y (after Z X),stop_ge_level Y (after X Z),
    stop_ge_level Z (after X Y),stop_ge_level Z (after Y X)]

theorem global_three_eight_ninths {n m k : ℕ} (X : Law n) (Y : Law m) (Z : Law k) :
    (8/9:ℝ)*R3 X Y Z≤H3 X Y Z := by
  have H := spread_bound X Y Z
  unfold pairtotal spread at H
  have A := tent_stop X (after Y Z) (after Z Y)
  have B := tent_stop Y (after Z X) (after X Z)
  have C := tent_stop Z (after X Y) (after Y X)
  have D := stop_ge_level X (averageAfter Y Z)
  have E := stop_ge_level Y (averageAfter Z X)
  have F := stop_ge_level Z (averageAfter X Y)
  unfold R3 H3 averageAfter at *
  linarith only [H,A,B,C,D,E,F]

theorem policy_floor {n m k : ℕ} (X : Law n) (Y : Law m) (Z : Law k) :
    ∃ v, PolicyValue (hiddenThreeTree X Y Z) v ∧
      (∀ w, PolicyValue (revealedThreeTree X Y Z) w → (8/9:ℝ)*w≤v) := by
  refine ⟨_,value_attained _,?_⟩
  intro w hw
  apply (mul_le_mul_of_nonneg_left (value_dominates hw) (by norm_num : (0:ℝ)≤8/9)).trans
  rw [hiddenThree_value,revealedThree_value]
  exact global_three_eight_ninths X Y Z

#print axioms spread_bound
#print axioms global_three_seven_eighths
#print axioms global_three_eight_ninths
#print axioms policy_floor
end
end OrderValue
