import MathProofs.OrderValueSharpGlobal.Core.RCapSound
import MathProofs.OrderValueSharpGlobal.Core.StrongLeaf
import MathProofs.OrderValueSharpGlobal.Core.TightSGuards
import MathProofs.OrderValueSharpGlobal.Core.GuardedFromEnvelope
import MathProofs.OrderValueTighterPolicy

namespace SharpIntervals
open OrderValue

structure Raw where
  (b ka kx ky kz kp ku kv : ℝ)

namespace Raw
noncomputable section
def a (r : Raw) := r.b*r.ka
def x (r : Raw) := r.a*r.kx
def y (r : Raw) := r.a*r.ky
def z (r : Raw) := r.a*r.kz
def ba (r : Raw) := r.b*(1-r.ka)
def cb (r : Raw) := 1-r.b
def ca (r : Raw) := 1-r.a
def dp (r : Raw) := r.kp*min (min (r.a*(1-r.kx)) r.cb) ((r.ka*r.kx)*r.cb)
def du (r : Raw) := r.ku*min (min (max 0 (r.b-r.y)) r.ca) (r.ky*r.ca)
def dv (r : Raw) := r.kv*min (min (max 0 (r.b-r.z)) r.ba) (r.kz*r.ba)
def p (r : Raw) := r.x+r.dp
def u (r : Raw) := r.y+r.du
def v (r : Raw) := r.z+r.dv
end
end Raw

structure Contains (C : CapsRegion) (r : Raw) : Prop where
  b : Inside C.b r.b
  ka : Inside C.ka r.ka
  kx : Inside C.kx r.kx
  ky : Inside C.ky r.ky
  kz : Inside C.kz r.kz
  kp : Inside C.kp r.kp
  ku : Inside C.ku r.ku
  kv : Inside C.kv r.kv

structure RawUnit (r : Raw) : Prop where
  b : r.b ∈ Set.Icc 0 1
  ka : r.ka ∈ Set.Icc 0 1
  kx : r.kx ∈ Set.Icc 0 1
  ky : r.ky ∈ Set.Icc 0 1
  kz : r.kz ∈ Set.Icc 0 1
  kp : r.kp ∈ Set.Icc 0 1
  ku : r.ku ∈ Set.Icc 0 1
  kv : r.kv ∈ Set.Icc 0 1

structure Represents {n m l : ℕ} (r : Raw) (X : Law n) (Y : Law m) (Z : Law l) : Prop where
  hX : mu X = r.a
  hY : mu Y = r.b
  hZ : mu Z = 1
  hx : cap X r.b = r.x
  hy : cap Y r.a = r.y
  hz : cap Z r.a = r.z
  hp : cap X 1 = r.p
  hu : cap Y 1 = r.u
  hv : cap Z r.b = r.v

theorem raw_ba (r : Raw) : r.ba = r.b-r.a := by unfold Raw.ba Raw.a; ring

theorem model_a_nonneg {r : Raw} (h : RawUnit r) : 0 ≤ r.a := mul_nonneg h.b.1 h.ka.1
theorem model_a_le {r : Raw} (h : RawUnit r) : r.a ≤ r.b := by
  simpa only [Raw.a,mul_one] using mul_le_mul_of_nonneg_left h.ka.2 h.b.1

theorem exactK_nonneg : 0 ≤ exactK :=
  (by norm_num : (0 : ℝ) ≤ 1769950275/10000000000).trans candidate_k_interval.1

theorem lift_rationalK {j h : ℝ} (hh : 0 ≤ h)
    (bound : j-(1769950275/10000000000)*h ≤ 0) : j-exactK*h ≤ 0 := by
  have hh' := mul_le_mul_of_nonneg_right candidate_k_interval.1 hh
  unfold exactK
  linarith only [bound,hh']

end SharpIntervals
