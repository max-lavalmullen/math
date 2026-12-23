import MathProofs.EqualMeansFrontier.EqualMeansMiddleTail
namespace OrderValue
noncomputable section

def twoTest (w a : ℝ) (f : ℝ → ℝ) : ℝ := w*f 0+(1-w)*f a

theorem law_test_const {n : ℕ} (X : Law n) (r : ℝ) : lawTest X (fun _ => r)=r := by
  unfold lawTest
  rw [←Finset.sum_mul,X.mass,one_mul]

theorem law_test_abs_diff_const {n : ℕ} (X : Law n) (f g : ℝ → ℝ) (r : ℝ)
    (h : ∀ x, 0≤x → |f x-g x|≤r) :
    |lawTest X f-lawTest X g|≤r := by
  have H := law_test_difference X f g (fun _ => r) h
  rwa [law_test_const] at H

theorem law_test_coordinate_lip {n : ℕ} (X : Law n) (f : ℝ → ℝ → ℝ)
    (h : ∀ s t x, |f s x-f t x|≤|s-t|) :
    ∀ s t, |lawTest X (f s)-lawTest X (f t)|≤|s-t| :=
  fun s t => law_test_abs_diff_const X (f s) (f t) _ (fun x _ => h s t x)

theorem two_test_diff_const {w a : ℝ} (w0 : 0≤w) (w1 : w≤1) (f g : ℝ → ℝ) (r : ℝ)
    (h : ∀ x, |f x-g x|≤r) :
    |twoTest w a f-twoTest w a g|≤r := by
  unfold twoTest
  rw [show w*f 0+(1-w)*f a-(w*g 0+(1-w)*g a)=w*(f 0-g 0)+(1-w)*(f a-g a) by ring]
  calc
    _ ≤ |w*(f 0-g 0)|+|(1-w)*(f a-g a)| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul,abs_mul,abs_of_nonneg w0,abs_of_nonneg (sub_nonneg.mpr w1)]
      have A := mul_le_mul_of_nonneg_left (h 0) w0
      have B := mul_le_mul_of_nonneg_left (h a) (sub_nonneg.mpr w1)
      linarith only [A,B]

def jointLawTest {n m t : ℕ} (X : Law n) (Y : Law m) (Z : Law t) (f : ℝ → ℝ → ℝ → ℝ) : ℝ :=
  lawTest X (fun x => lawTest Y (fun y => lawTest Z (f x y)))

def equalLimitJoint (f : ℝ → ℝ → ℝ → ℝ) : ℝ :=
  twoTest (equalFrontierC/(2+equalFrontierC)) (1+equalFrontierC/2)
    (fun y => twoTest equalFrontierC (1+equalFrontierC/(2+equalFrontierC)/2) (f 1 y))

theorem equal_near_optimal_joint (cover : EqualMeanClassifies)
    {n m t : ℕ} (X : Law n) (Y : Law m) (Z : Law t)
    (mx : mu X=1) (my : mu Y=1) (mz : mu Z=1)
    {a b c ε : ℝ} (ha : stop X 1=1+a) (hb : stop Y 1=1+b) (hc : stop Z 1=1+c)
    (ab : a≤b) (bc : b≤c) (eps0 : 0≤ε)
    (hε : equalUnitGap X Y Z ≤ ε) (hs : ε<equalFrontierOutsideMargin)
    (f : ℝ → ℝ → ℝ → ℝ)
    (lipX : ∀ s t y z, |f s y z-f t y z|≤|s-t|)
    (lipY : ∀ x s t z, |f x s z-f x t z|≤|s-t|)
    (lipZ : ∀ x y s t, |f x y s-f x y t|≤|s-t|)
    (bounded : ∀ x y z, |f x y z|≤1) :
    |jointLawTest X Y Z f-equalLimitJoint f|≤52*ε+9*Real.sqrt (ε/3) := by
  let F := fun x => lawTest Y (fun y => lawTest Z (f x y))
  let G := fun y => lawTest Z (f 1 y)
  let cstar := equalFrontierC
  let bstar := cstar/(2+cstar)
  let mstar := 1+bstar/2
  let alpha := 1+cstar/2
  have A := law_test_difference X F (fun _ => F 1) (fun x => |x-1|) (fun x _ =>
    law_test_coordinate_lip Y (fun x y => lawTest Z (f x y)) (fun s t y =>
      law_test_coordinate_lip Z (fun x z => f x y z) (fun s t z => lipX s t y z) s t) x 1)
  rw [law_test_const,unit_abs_deviation X mx,ha,show 1+a-1=a by ring] at A
  have aa := (equal_near_optimal_escape cover X Y Z mx my mz ha hb hc ab bc (R:=2) (by norm_num) hε hs).1
  have B := equal_near_optimal_middle cover X Y Z mx my mz ha hb hc ab bc eps0 hε hs G
    (law_test_coordinate_lip Z (fun y z => f 1 y z) (lipY 1))
  change |lawTest Y G-twoTest bstar alpha G|≤_ at B
  have cs0 : 0≤cstar := by dsimp [cstar]; linarith [equalFrontier_c_range.1]
  have bs0 : 0≤bstar := by dsimp [bstar]; positivity
  have bs1 : bstar≤1 := (div_le_one (by linarith : 0<2+cstar)).2 (by linarith)
  have C := two_test_diff_const (a:=alpha) bs0 bs1 G (fun y => twoTest cstar mstar (f 1 y))
    (7*ε+3*Real.sqrt (ε/3)) (fun y => equal_near_optimal_bulk cover X Y Z mx my mz ha hb hc ab bc eps0 hε hs
      (f 1 y) (lipZ 1 y) (bounded 1 y))
  change |lawTest X F-equalLimitJoint f|≤_
  change |lawTest X F-F 1|≤2*a at A
  have D : equalLimitJoint f=twoTest bstar alpha (fun y => twoTest cstar mstar (f 1 y)) := rfl
  -- F(1) and the intermediate lawTest Y G are definitionally identical.
  have A' : |lawTest X F-lawTest Y G|≤2*a := A
  rw [D]
  calc
    _ = |(lawTest X F-lawTest Y G)+(lawTest Y G-twoTest bstar alpha G)+
      (twoTest bstar alpha G-twoTest bstar alpha (fun y => twoTest cstar mstar (f 1 y)))| := by congr 1 <;> ring
    _ ≤ |(lawTest X F-lawTest Y G)+(lawTest Y G-twoTest bstar alpha G)|+
      |twoTest bstar alpha G-twoTest bstar alpha (fun y => twoTest cstar mstar (f 1 y))| := abs_add_le _ _
    _ ≤ _ := by
      have Q := abs_add_le (lawTest X F-lawTest Y G) (lawTest Y G-twoTest bstar alpha G)
      linarith only [A',B,C,Q,aa]

#print axioms law_test_const
#print axioms law_test_coordinate_lip
#print axioms two_test_diff_const
#print axioms equal_near_optimal_joint
end
end OrderValue
