import Mathlib.Tactic
import Mathlib.Data.Real.Sqrt
namespace DecisionStoppingTiming.DynamicConflict
noncomputable section
def row (x m c h z:ℝ):ℝ := max 0 (max (x-z-c*m) ((1-h)*x-h*z-c*m))
def gap (x y m c h δ:ℝ):ℝ :=
  row x m c h x + row y (1-m) c h y -
  (row x m c h (x+δ)+row y (1-m) c h (y-δ))

theorem row_nonneg (x m c h z:ℝ):0 ≤ row x m c h z:=le_max_left _ _
theorem row_stop2 (x m c h z:ℝ):x-z-c*m ≤ row x m c h z:=(le_max_left _ _).trans (le_max_right _ _)
theorem row_stop3 (x m c h z:ℝ):(1-h)*x-h*z-c*m ≤ row x m c h z:=(le_max_right _ _).trans (le_max_right _ _)
theorem row_ge (x m c h z:ℝ) (XZ:x ≤ z) (CM:0 ≤ c*m):
    row x m c h z=max 0 ((1-h)*x-h*z-c*m):=by
  unfold row
  have L:x-z-c*m ≤ 0:=by linarith
  rcases le_total ((1-h)*x-h*z-c*m) 0 with H|H
  · rw [max_eq_left H,max_eq_left (max_le L H)]
  · rw [max_eq_right (L.trans H)]
theorem row_base (x m c h:ℝ) (CM:0 ≤ c*m):
    row x m c h x=max 0 ((1-2*h)*x-c*m):=by
  rw [row_ge _ _ _ _ _ le_rfl CM]
  congr 1 <;> ring

theorem directional (x y m c h δ:ℝ)
    (X:0 ≤ x) (Y:0 ≤ y) (M:0 ≤ m  ∧  m ≤ 1) (C:0 ≤ c)
    (H:0 ≤ h  ∧  h ≤ 1/2) (D:0 ≤ δ) (A:2*x+δ ≤ m) :
    (1+m)*gap x y m c h δ ≤ h*(1-2*h)*m*(1-m):=by
  let g:=gap x y m c h δ
  have N:0 ≤ 1-m:=by linarith [M.2]
  have K:0 ≤ 1-2*h:=by linarith [H.2]
  have CM:0 ≤ c*m:=mul_nonneg C M.1
  have CN:0 ≤ c*(1-m):=mul_nonneg C N
  have HD:0 ≤ h*δ:=mul_nonneg H.1 D
  have B₁:=row_base x m c h CM
  have B₂:=row_base y (1-m) c h CN
  have A₁:=row_ge x m c h (x+δ) (by linarith) CM
  have A₂:=row_stop3 y (1-m) c h (y-δ)
  have A₃:=row_stop2 y (1-m) c h (y-δ)
  have Q:row x m c h x-row x m c h (x+δ) ≤ h*δ:=by
    rw [B₁,A₁]
    rcases le_total ((1-2*h)*x-c*m) 0 with L|L
    · rw [max_eq_left L];linarith [le_max_left (0:ℝ) ((1-h)*x-h*(x+δ)-c*m)]
    · rw [max_eq_right L];nlinarith [le_max_right (0:ℝ) ((1-h)*x-h*(x+δ)-c*m)]
  by_cases G:0<g
  · have Z₂:row y (1-m) c h y=0:=by
      by_contra F
      have P:0<row y (1-m) c h y:=lt_of_le_of_ne (row_nonneg ..) (Ne.symm F)
      have L:0 ≤ (1-2*h)*y-c*(1-m):=by
        by_contra F;rw [B₂,max_eq_left (le_of_not_ge F)] at P;linarith
      rw [B₂,max_eq_right L] at P
      have E:row y (1-m) c h y=(1-2*h)*y-c*(1-m):=B₂.trans (max_eq_right L)
      change 0<row x m c h x+row y (1-m) c h y-(row x m c h (x+δ)+row y (1-m) c h (y-δ)) at G
      rw [E] at G
      nlinarith only [Q,A₂,G]
    have P₁:0<row x m c h x:=by
      change 0<row x m c h x+row y (1-m) c h y-(row x m c h (x+δ)+row y (1-m) c h (y-δ)) at G
      rw [Z₂] at G
      linarith [row_nonneg x m c h (x+δ),row_nonneg y (1-m) c h (y-δ)]
    have E₁:row x m c h x=(1-2*h)*x-c*m:=by
      rcases le_total ((1-2*h)*x-c*m) 0 with L|L
      · rw [B₁,max_eq_left L] at P₁;linarith
      · exact B₁.trans (max_eq_right L)
    have G0:g ≤ h*δ:=by
      dsimp [g,gap];rw [Z₂];linarith [Q,row_nonneg y (1-m) c h (y-δ)]
    have G1:g ≤ (1-2*h)*x-c*m:=by
      dsimp [g,gap];rw [Z₂,E₁];linarith [row_nonneg x m c h (x+δ),row_nonneg y (1-m) c h (y-δ)]
    have G2:(1-h)*δ+g ≤ c*(1-m):=by
      dsimp [g,gap];rw [Z₂];nlinarith only [Q,A₃]
    have G3:=mul_le_mul_of_nonneg_right G1 N
    have G4:=mul_le_mul_of_nonneg_right G2 M.1
    have XN:2*x*(1-2*h)*(1-m)+δ*(1-2*h)*(1-m) ≤ m*(1-2*h)*(1-m):=by
      have L:=mul_le_mul_of_nonneg_right A (mul_nonneg K N)
      nlinarith only [L]
    have E:2*g+δ*((1-2*h)*(1-m)+2*m*(1-h)) ≤ (1-2*h)*m*(1-m):=by
      nlinarith only [G3,G4,XN]
    have CO:0 ≤ (1-2*h)*(1-m)+2*m*(1-h):=by
      apply add_nonneg (mul_nonneg K N)
      exact mul_nonneg (mul_nonneg (by norm_num) M.1) (by linarith [H.2])
    have E2:=mul_le_mul_of_nonneg_right E H.1
    have E3:=mul_le_mul_of_nonneg_right G0 CO
    change (1+m)*g ≤ _
    nlinarith only [E2,E3]
  · change (1+m)*g ≤ _
    exact (mul_nonpos_of_nonneg_of_nonpos (by linarith [M.1]) (le_of_not_gt G)).trans
      (mul_nonneg (mul_nonneg (mul_nonneg H.1 K) M.1) N)

theorem shape (m:ℝ):m*(1-m) ≤ (3-2*Real.sqrt 2)*(1+m):=by
  have R:Real.sqrt 2 ^ 2=2:=Real.sq_sqrt (by norm_num)
  nlinarith only [sq_nonneg (m-(Real.sqrt 2-1)),R]

theorem directional_sharp_upper (x y m c h δ:ℝ)
    (X:0 ≤ x) (Y:0 ≤ y) (M:0 ≤ m  ∧  m ≤ 1) (C:0 ≤ c)
    (H:0 ≤ h  ∧  h ≤ 1/2) (D:0 ≤ δ) (A:2*x+δ ≤ m):
    gap x y m c h δ ≤ (3-2*Real.sqrt 2)/8:=by
  have B:=directional x y m c h δ X Y M C H D A
  have N:0 ≤ 1-m:=by linarith [M.2]
  have HK:0 ≤ h*(1-2*h):=mul_nonneg H.1 (by linarith [H.2])
  have U:h*(1-2*h) ≤ 1/8:=by nlinarith [sq_nonneg (h-1/4)]
  have S:=mul_le_mul_of_nonneg_right U (mul_nonneg M.1 N)
  have T:=mul_le_mul_of_nonneg_left (shape m) (show 0 ≤ (1:ℝ)/8 by norm_num)
  have W:(1+m)*gap x y m c h δ ≤ (1+m)*((3-2*Real.sqrt 2)/8):=by nlinarith only [B,S,T]
  exact le_of_mul_le_mul_left W (by linarith [M.1])

theorem symm_gap (x y m c h δ:ℝ):
    gap x y m c h δ=gap y x (1-m) c h (-δ):=by
  unfold gap
  rw [show 1-(1-m)=m by ring,show y+-δ=y-δ by ring,show x- -δ=x+δ by ring]
  ring

theorem global_upper (x y m c h δ:ℝ)
    (X:0 ≤ x) (Y:0 ≤ y) (M:0 ≤ m  ∧  m ≤ 1) (C:0 ≤ c) (H:0 ≤ h)
    (A:2*x+δ ≤ m) (B:2*y-δ ≤ 1-m):
    gap x y m c h δ ≤ (3-2*Real.sqrt 2)/8:=by
  by_cases P:h ≤ 1/2
  · rcases le_total 0 δ with D|D
    · exact directional_sharp_upper x y m c h δ X Y M C ⟨H,P⟩ D A
    · rw [symm_gap]
      exact directional_sharp_upper y x (1-m) c h (-δ) Y X (by constructor <;> linarith [M.1,M.2]) C ⟨H,P⟩ (by linarith) (by linarith)
  · have K:1-2*h ≤ 0:=by linarith
    have CM:=mul_nonneg C M.1
    have CN:=mul_nonneg C (show 0 ≤ 1-m by linarith [M.2])
    unfold gap
    rw [row_base x m c h CM,row_base y (1-m) c h CN,max_eq_left (sub_nonpos.mpr ((mul_nonpos_of_nonpos_of_nonneg K X).trans CM)),max_eq_left (sub_nonpos.mpr ((mul_nonpos_of_nonpos_of_nonneg K Y).trans CN))]
    have S:0 ≤ 3-2*Real.sqrt 2:=by
      have R:Real.sqrt 2 ^ 2=2:=Real.sq_sqrt (by norm_num)
      nlinarith [sq_nonneg (Real.sqrt 2-1)]
    linarith [row_nonneg x m c h (x+δ),row_nonneg y (1-m) c h (y-δ)]

#print axioms global_upper
end
end DecisionStoppingTiming.DynamicConflict
