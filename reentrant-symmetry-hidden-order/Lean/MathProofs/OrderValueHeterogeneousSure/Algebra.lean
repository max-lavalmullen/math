import MathProofs.OrderValueHorizonJensen
namespace OrderValue
namespace HeterogeneousSure
open Finset
noncomputable section

/-- A stop-loss stage of an arbitrary nonnegative integrable offer. -/
structure StageShape (F : ℝ → ℝ) : Prop where
  mono : Monotone F
  lower : ∀ t, t ≤ F t
  mean_nonneg : 0 ≤ F 0
  upper : ∀ t, 0 ≤ t → F t ≤ F 0 + t
  put : ∀ a b, 0 ≤ a → a ≤ b → b * (F a - F 0) ≤ a * (F b - F 0)

def deficit (F : ℝ → ℝ) (B c : ℝ) : ℝ := B - max c (F 0)
def surplus (F : ℝ → ℝ) (B c : ℝ) : ℝ := F c - B

/-- All active lower sure offers obey two simultaneous linear bounds. -/
theorem active_pair_bounds {F:ℝ→ℝ}(hF:StageShape F) {B c:ℝ}
    (c0:0≤c)(cb:c≤B)(muB:F 0≤B)(active:B≤F c):
    0≤deficit F B c ∧ 0≤surplus F B c ∧
    2*deficit F B c+surplus F B c≤B ∧
    3*deficit F B c+2*surplus F B c≤F B:=by
  let A:=max c (F 0)
  let x:=B-A
  let d:=F c-A
  have A0:0≤A:=c0.trans (le_max_left _ _)
  have AB:A≤B:=max_le cb muB
  have dx:x≤d:=by dsimp [x,d];linarith
  have x0:0≤x:=sub_nonneg.mpr AB
  have d0:0≤d:=x0.trans dx
  have dA:d≤A:=by
    dsimp [d]
    linarith only [hF.upper c c0,le_max_left c (F 0),le_max_right c (F 0)]
  have Cc:F c≤F B:=hF.mono cb
  have put:=hF.put c B c0 cb
  have t:c*(F B-F c)≥(B-c)*(F c-F 0):=by nlinarith only [put]
  have u:A*(F B-F c)≥c*(F B-F c):=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (sub_nonneg.mpr Cc)
  have v:(B-c)*(F c-F 0)≥x*d:=by
    have X:x≤B-c:=by dsimp [x];linarith only [le_max_left c (F 0)]
    have D:d≤F c-F 0:=by dsimp [d];linarith only [le_max_right c (F 0)]
    exact mul_le_mul X D d0 (sub_nonneg.mpr cb)
  have AC: A*(F B-F c)≥x*d:=le_trans v (le_trans t u)
  have C:2*d+x≤F B:=by
    by_cases hh:A=0
    · have dd:d=0:=le_antisymm (hh ▸ dA) d0
      have xx:x=0:=le_antisymm (dd ▸ dx) x0
      rw [dd,xx];simp only [mul_zero,add_zero]
      exact hF.mean_nonneg.trans (hF.mono (c0.trans cb))
    · have Ap:0<A:=lt_of_le_of_ne A0 (Ne.symm hh)
      by_contra! contra
      have P:=mul_nonneg (sub_nonneg.mpr dA) (sub_nonneg.mpr (dx.trans dA))
      have Q:=mul_lt_mul_of_pos_left contra Ap
      dsimp [d,x] at AC P Q
      nlinarith only [P,Q,AC]
  change 0≤x ∧ 0≤F c-B ∧ 2*x+(F c-B)≤B ∧ 3*x+2*(F c-B)≤F B
  exact ⟨x0,sub_nonneg.mpr active,by dsimp [x,d] at *;linarith,by dsimp [x,d] at *;linarith⟩

/-- Uniform arithmetic comparison valid at every integer number of active
lower sure offers, not a continuous-horizon relaxation. -/
theorem uniform_loss_arithmetic (m:ℕ)(hm:1≤m)(x y:ℝ)(hx:0≤x)(hy:0≤y):
    25*((m-1:ℝ)*x+min x y) ≤
      ((m:ℝ)+1)*((m:ℝ)+2)*((5/2:ℝ)*x+(3/2:ℝ)*y)+(m:ℝ)*y:=by
  let M:ℝ:=m
  let N:ℝ:=(M+1)*(M+2)
  have p1:0≤(M-3)*(M-4):=by
    by_cases H:m≤3
    · have H':M≤3:=by dsimp [M]; exact_mod_cast H
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · have H':4≤M:=by dsimp [M]; exact_mod_cast (show 4≤m by omega)
      exact mul_nonneg (by linarith) (by linarith)
  have p2:0≤(M-1)*(M-2):=by
    by_cases H:m=1
    · simp [M,H]
    · have H':2≤M:=by dsimp [M]; exact_mod_cast (show 2≤m by omega)
      exact mul_nonneg (by linarith) (by linarith)
  have A:0≤(5/2:ℝ)*N-25*(M-1):=by dsimp [N];nlinarith only [p1]
  have C:0≤4*N-24*M:=by dsimp [N];nlinarith only [p2]
  change 25*((M-1)*x+min x y)≤N*((5/2:ℝ)*x+(3/2:ℝ)*y)+M*y
  by_cases hh:y≤x
  · rw [min_eq_right hh]
    have Q:=mul_nonneg A (sub_nonneg.mpr hh)
    have W:=mul_nonneg C hy
    nlinarith only [Q,W]
  · have xy:x≤y:=le_of_not_ge hh
    rw [min_eq_left xy]
    have M0:0≤M:=Nat.cast_nonneg _
    have N0:0≤N:=by dsimp [N];positivity
    have Q:=mul_nonneg (show 0≤(3/2:ℝ)*N+M by positivity) (sub_nonneg.mpr xy)
    have W:=mul_nonneg C hx
    nlinarith only [Q,W]

#print axioms active_pair_bounds
#print axioms uniform_loss_arithmetic
end
end HeterogeneousSure
end OrderValue
