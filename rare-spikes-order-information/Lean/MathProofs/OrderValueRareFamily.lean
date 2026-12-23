import MathProofs.OrderValueCounterexample
import Mathlib.Data.Real.Sqrt

namespace OrderValue
noncomputable section

def rare (a e : ℝ) (ha : 0≤a) (he : 0<e) (he1 : e≤1) : Law 2 :=
  two e 0 (a/e) he.le he1 (by norm_num) (div_nonneg ha he.le)

def shoulder (a q : ℝ) (ha : 0≤a) (hq : 0≤q) (hq1 : q≤1) : Law 2 :=
  two q a (1+a/2) hq hq1 ha (by linarith)

def hLimit (a q : ℝ) := 1+a/2+q*a/12
def rLimit (a q : ℝ) := hLimit a q+a*(1+q)/12
def hSlope (a q : ℝ) := (1+q*a/4+(1-q)/2)/3
def rSlope (a q : ℝ) := (4-a/2+q*a/2)/6

theorem rare_exact (a q e : ℝ)
    (a0 : (1/2:ℝ)≤a) (a1 : a≤3/5) (q0 : (1/5:ℝ)≤q) (q1 : q≤3/10)
    (he : 0<e) (e1 : e≤1/100)
    (balance : (1-q)*a+q*(1+a/2)=1-a/2) :
    H3 (rare a e (by linarith) he (by linarith))
        (shoulder a q (by linarith) (by linarith) (by linarith)) counterZ=hLimit a q-e*hSlope a q ∧
    R3 (rare a e (by linarith) he (by linarith))
        (shoulder a q (by linarith) (by linarith) (by linarith)) counterZ=rLimit a q-e*rSlope a q := by
  let X := rare a e (by linarith) he (by linarith)
  let Y := shoulder a q (by linarith) (by linarith) (by linarith)
  let Z := counterZ
  change H3 X Y Z=_ ∧ R3 X Y Z=_
  have A : 0≤a := by linarith
  have Q : 0≤q := by linarith
  have Q1 : q≤1 := by linarith
  have E1 : e≤1 := by linarith
  have QB : q*a≤a := by simpa using mul_le_mul_of_nonneg_right Q1 A
  have Q0 : 0≤q*a := mul_nonneg Q A
  have EB : e*(1-a/2)≤e := by
    simpa using mul_le_mul_of_nonneg_left (show 1-a/2≤1 by linarith) he.le
  have EB0 : 0≤e*(1-a/2) := mul_nonneg he.le (by linarith)
  have EX : e*(a/e)=a := mul_div_cancel₀ _ he.ne'
  have spikeHigh : (2:ℝ)≤a/e := (le_div_iff₀ he).2 (by linarith only [a0,e1])
  have MX : mu X=a := by
    dsimp [X,rare]
    rw [(two_calc _ _ _ 0 _ _ _ _).1]
    linarith only [EX]
  have MY : mu Y=1-a/2 := by
    dsimp [Y,shoulder]
    exact ((two_calc _ _ _ 0 _ _ _ _).1).trans balance
  have MZ : mu Z=1 := by simp [Z,counterZ,mu]
  have SX (t : ℝ) (h0 : 0≤t) (h2 : t≤2) : stop X t=(1-e)*t+a := by
    dsimp [X,rare]
    rw [(two_calc _ _ _ t _ _ _ _).2,max_eq_right h0,max_eq_left (h2.trans spikeHigh),EX]
  have SZ (t : ℝ) : stop Z t=max 1 t := by simp [Z,counterZ,stop]
  have SY (t : ℝ) : stop Y t=(1-q)*max a t+q*max (1+a/2) t := by
    dsimp [Y,shoulder]
    exact (two_calc _ _ _ _ _ _ _ _).2
  have AYZ : after Y Z=1+q*a/2 := by
    rw [after,MZ,SY,max_eq_right (by linarith only [a1] : a≤1),
      max_eq_left (by linarith only [a0] : (1:ℝ)≤1+a/2)]
    ring
  have AZY : after Z Y=1 := by
    rw [after,MY,SZ,max_eq_left (by linarith only [a0] : 1-a/2≤1)]
  have AZX : after Z X=1 := by
    rw [after,MX,SZ,max_eq_left (by linarith only [a1] : a≤1)]
  have AXZ : after X Z=1+a-e := by
    rw [after,MZ,SX 1 (by norm_num) (by norm_num)]
    ring
  have AXY : after X Y=1+a/2-e*(1-a/2) := by
    rw [after,MY,SX _ (by linarith only [a1]) (by linarith only [a0])]
    ring
  have AYX : after Y X=1-a/2 := by
    rw [after,MX,SY,max_self,max_eq_left (by linarith only [a1] : a≤1+a/2)]
    exact balance
  unfold H3 R3 averageAfter
  rw [AYZ,AZY,AZX,AXZ,AXY,AYX]
  rw [SX _ (by linarith only [Q0]) (by linarith only [QB,a1]),
      SX _ (by linarith only [Q0]) (by linarith only [QB,a1]),
      SX 1 (by norm_num) (by norm_num), SY, SY, SY, SZ, SZ, SZ]
  rw [max_eq_right (by linarith only [a1,e1] : a≤(1+(1+a-e))/2),
      max_eq_left (by linarith only [he] : (1+(1+a-e))/2≤1+a/2),
      max_eq_right (by linarith only [a1] : a≤1),
      max_eq_left (by linarith only [a0] : (1:ℝ)≤1+a/2),
      max_eq_right (by linarith only [e1] : a≤1+a-e),
      max_eq_right (by linarith only [a0,e1] : 1+a/2≤1+a-e),
      max_eq_left (by linarith only [EB0] : (1+a/2-e*(1-a/2)+(1-a/2))/2≤1),
      max_eq_right (by linarith only [a0,EB,e1] : (1:ℝ)≤1+a/2-e*(1-a/2)),
      max_eq_left (by linarith only [a0] : 1-a/2≤1)]
  unfold hSlope rSlope rLimit hLimit
  constructor <;> ring

#print axioms rare_exact
end
end OrderValue
