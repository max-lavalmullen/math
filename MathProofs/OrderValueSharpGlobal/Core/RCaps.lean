import MathProofs.OrderValueSharpGlobal.Core.CapPackets
import MathProofs.OrderValueSharpGlobal.Core.LooseEval
namespace SharpIntervals
open OrderValue

structure RInputs where
  (A b p E V s S2 S3 t2 t3 d2 d3 dom q loss gap cb : B)

def rInputs (C : CapsRegion) : RInputs :=
  let M := capBoxes C
  let a := M.a
  let b := M.b
  let cb := sub uno b
  let ca := sub uno a
  let ba := mul b (sub uno C.ka)
  let dp := mul C.kp (inf (inf (mul a (sub uno C.kx)) cb) (mul (mul C.ka C.kx) cb))
  let du := mul C.ku (inf (inf (sup zer (sub b M.y)) ca) (mul C.ky ca))
  let dv := mul C.kv (inf (inf (sup zer (sub b M.z)) ba) (mul C.kz ba))
  let E := cut (sub b M.u) (sub (add ba M.Y) du)
  let V := cut (sub b M.v) (sub (add ba M.Z) dv)
  let d2 := sub M.z M.p
  let d3 := cut (sub M.y M.x) (mul a (sub C.ky C.kx))
  let t2 := cut (mul (add (sub a M.p) M.Z) haf) (add (mul d2 haf) M.Z)
  let t3 := cut (mul (sub (add a M.Y) M.x) haf) (add (mul d3 haf) M.Y)
  let s := cut (div dp cb) (mul C.kp (inf (div (inf (mul a (sub uno C.kx)) cb) cb) (mul C.ka C.kx)))
  let S2 := cut (div du ca) (mul C.ku (inf (div (inf (sup zer (sub b M.y)) ca) ca) C.ky))
  let S3 := cut (div dv ba) (mul C.kv C.kz)
  let D := add ba M.Y
  let loss := add cb V
  ⟨a,b,M.p,E,V,s,S2,S3,t2,t3,d2,d3,D,ca,loss,ba,cb⟩

def rGuards (I : RInputs) : Bool :=
  decide (0 < I.gap.lo) && decide (0 < I.cb.lo) && decide (0 < I.q.lo) &&
  decide (0 ≤ I.d2.lo) && decide (0 ≤ I.d3.lo) &&
  decide (0 < I.t2.lo) && decide (0 < I.t3.lo) &&
  decide (0 < (add I.q I.t2).lo)

theorem min_div_right {x y t : ℝ} (h : 0 < t) : min x y / t = min (x/t) (y/t) := by
  rcases le_total x y with U|U
  · rw [min_eq_left U, min_eq_left (div_le_div_of_nonneg_right U h.le)]
  · rw [min_eq_right U, min_eq_right (div_le_div_of_nonneg_right U h.le)]

theorem increment_slope {x y r k t : ℝ} (ht : 0 < t) :
    k*min (min x y) (r*t)/t = k*min (min x y/t) r := by
  rw [mul_div_assoc,min_div_right ht,mul_div_cancel_right₀ _ ht.ne']

theorem increment_third {a b kz kv : ℝ} (hao : 0 ≤ a) (hab : a ≤ b)
    (k0 : 0 ≤ kz) (k1 : kz ≤ 1) :
    kv*min (min (max 0 (b-a*kz)) (b-a)) (kz*(b-a)) = kv*(kz*(b-a)) := by
  have Z := mul_le_mul_of_nonneg_left k1 hao
  have S := mul_le_mul_of_nonneg_right k1 (sub_nonneg.mpr hab)
  have d : b-a ≤ max 0 (b-a*kz) := (by linarith : b-a ≤ b-a*kz).trans (le_max_right _ _)
  rw [min_eq_right d, min_eq_right (by simpa using S)]

#print axioms increment_slope
#print axioms increment_third
end SharpIntervals
