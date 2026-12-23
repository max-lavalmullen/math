import MathProofs.OrderValueSharpGlobal.Core.SharpIntervals
import MathProofs.OrderValueSharpGlobal.Core.SharpActualRow
namespace SharpIntervals
open OrderValue

def absBox (a : B) : B := ⟨max 0 (max a.lo (-a.hi)),max a.hi (-a.lo)⟩
def zer : B := rat 0 1
def uno : B := rat 1 1
def haf : B := rat 1 2
theorem inside_zer : Inside zer 0 := by simpa using contains_rat 0 1 (by decide)
theorem inside_uno : Inside uno 1 := by simpa using contains_rat 1 1 (by decide)
theorem inside_haf : Inside haf (1/2 : ℝ) := by simpa using contains_rat 1 2 (by decide)
theorem val_0 : val 0 = 0 := by norm_num [val]

theorem abs_sound {a : B} {x : ℝ} (hx : Inside a x) : Inside (absBox a) |x| := by
  constructor
  · simp only [absBox,val_max,val_neg,val_0]
    exact max_le (abs_nonneg _) (max_le (hx.1.trans (le_abs_self x)) ((neg_le_neg hx.2).trans (neg_le_abs x)))
  · simp only [absBox,val_max,val_neg]
    rw [abs_eq_max_neg]
    exact max_le_max hx.2 (neg_le_neg hx.1)

-- The interval evaluation after the alternative cap/denominator
-- parameterizations are applied, so the tighter enclosures can be supplied.
def evalRows (a b p E V s S₂ S₃ t₂ t₃ d₂ d₃ dom q vLoss k : B) : B :=
  let alpha := mul (mul k (sub uno s)) haf
  let e := sub alpha s
  let ep := add alpha s
  let den := add q t₂
  let station := div (mul dom t₂) den
  let peak := div (mul d₂ dom) den
  let opt := fun z => sup zer (sup (neg (mul z dom)) (sub peak (mul z station)))
  let j₂ := inf (mul d₂ S₂) (mul d₂ (div E t₂))
  let j := inf (sub (add j₂ (mul s (absBox (sub E V)))) (mul alpha (add E V)))
    (sup (sub (opt e) (mul ep V)) (sub (opt ep) (mul e V)))
  let j₃ := inf (mul d₃ S₃) (mul d₃ (div vLoss t₃))
  let h₂ := add (add uno t₂) (sup zer (sub E (mul S₂ t₂)))
  let h₃ := sup uno (add (add b t₃) (sup zer (sub (add (sub uno b) V) (mul S₃ t₃))))
  sub (add j j₃) (mul k (add (add (sub (add uno a) p) h₂) h₃))

theorem evalRows_sound
    {A Bp PP EE VV SS S2 S3 T2 T3 D2 D3 Dom QQ Loss KK : B}
    {a b p E V s S₂ S₃ t₂ t₃ d₂ d₃ B q loss k : ℝ}
    (ha : Inside A a) (hb : Inside Bp b) (hp : Inside PP p)
    (hE : Inside EE E) (hV : Inside VV V) (hs : Inside SS s)
    (hS₂ : Inside S2 S₂) (hS₃ : Inside S3 S₃) (ht₂ : Inside T2 t₂)
    (ht₃ : Inside T3 t₃) (hd₂ : Inside D2 d₂) (hd₃ : Inside D3 d₃)
    (hB : Inside Dom B) (hq : Inside QQ q) (hL : Inside Loss loss)
    (hk : Inside KK k)
    (pt₂ : 0 < T2.lo) (pt₃ : 0 < T3.lo) (pDen : 0 < (add QQ T2).lo) :
    let α := k*(1-s)*(1/2)
    let opt := fun e : ℝ => max 0 (max (-(e*B)) (d₂*B/(q+t₂)-e*(B*t₂/(q+t₂))))
    let J := min (min (d₂*S₂) (d₂*(E/t₂))+s*|E-V|-α*(E+V))
      (max (opt (α-s)-(α+s)*V) (opt (α+s)-(α-s)*V))
    let U₃ := min (d₃*S₃) (d₃*(loss/t₃))
    let L₂ := 1+t₂+max 0 (E-S₂*t₂)
    let L₃ := max 1 (b+t₃+max 0 (1-b+V-S₃*t₃))
    Inside (evalRows A Bp PP EE VV SS S2 S3 T2 T3 D2 D3 Dom QQ Loss KK)
      (J+U₃-k*(1+a-p+L₂+L₃)) := by
  dsimp only [evalRows]
  have alpha := mul_sound (mul_sound hk (sub_sound inside_uno hs)) inside_haf
  have e := sub_sound alpha hs
  have ep := add_sound alpha hs
  have den := add_sound hq ht₂
  have peak := div_sound (mul_sound hd₂ hB) den pDen
  have station := div_sound (mul_sound hB ht₂) den pDen
  have op {I : SharpIntervals.B} {r : ℝ} (H : Inside I r) :=
    sup_sound inside_zer (sup_sound (neg_sound (mul_sound H hB)) (sub_sound peak (mul_sound H station)))
  have jj₂ := inf_sound (mul_sound hd₂ hS₂) (mul_sound hd₂ (div_sound hE ht₂ pt₂))
  have act := sub_sound (add_sound jj₂ (mul_sound hs (abs_sound (sub_sound hE hV)))) (mul_sound alpha (add_sound hE hV))
  have opt := sup_sound (sub_sound (op e) (mul_sound ep hV)) (sub_sound (op ep) (mul_sound e hV))
  have jj := inf_sound act opt
  have jj₃ := inf_sound (mul_sound hd₃ hS₃) (mul_sound hd₃ (div_sound hL ht₃ pt₃))
  have hh₂ := add_sound (add_sound inside_uno ht₂) (sup_sound inside_zer (sub_sound hE (mul_sound hS₂ ht₂)))
  have hh₃ := sup_sound inside_uno (add_sound (add_sound hb ht₃)
    (sup_sound inside_zer (sub_sound (add_sound (sub_sound inside_uno hb) hV) (mul_sound hS₃ ht₃))))
  exact sub_sound (add_sound jj jj₃)
    (mul_sound hk (add_sound (add_sound (sub_sound (add_sound inside_uno ha) hp) hh₂) hh₃))

#print axioms evalRows_sound
end SharpIntervals
