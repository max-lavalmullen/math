import MathProofs.OrderValueSharpGlobal.Core.BlendDyadic
namespace SharpIntervals
open OrderValue

def slopeCost (x : B) (f : Sl) : B := mul x f.d
theorem cost_upper {x : B} {f : Sl} {h u v : ℝ} (hx : Inside x h)
    (hf : Satisfies f h u v) : v-u ≤ val (slopeCost x f).hi := by
  obtain ⟨_,_,d,hd,hs⟩ := hf
  change v-u=h*d at hs
  rw [hs]
  exact (mul_sound hx hd).2

def steps (a b k p w y z d : B) : Sl × Sl × Sl × Sl × Sl :=
  let A := ofConst a
  let C := ofConst b
  let K := ofConst k
  let o := ofConst kZero
  (blendEval A C K (ofStep p) o o o o,
   blendEval A C K (ofConst p) (ofStep w) o o o,
   blendEval A C K (ofConst p) (ofConst w) (ofStep y) o o,
   blendEval A C K (ofConst p) (ofConst w) (ofConst y) (ofStep z) o,
   blendEval A C K (ofConst p) (ofConst w) (ofConst y) (ofConst z) (ofStep d))

def stepGuards (a b k p w y z d : B) : Bool :=
  let A := ofConst a
  let C := ofConst b
  let K := ofConst k
  let o := ofConst kZero
  blendGood A C K (ofStep p) o o o o &&
  blendGood A C K (ofConst p) (ofStep w) o o o &&
  blendGood A C K (ofConst p) (ofConst w) (ofStep y) o o &&
  blendGood A C K (ofConst p) (ofConst w) (ofConst y) (ofStep z) o &&
  blendGood A C K (ofConst p) (ofConst w) (ofConst y) (ofConst z) (ofStep d)

def stepCosts (a b k p w y z d : B) : B :=
  let (f1,f2,f3,f4,f5) := steps a b k p w y z d
  add (add (add (add (slopeCost p f1) (slopeCost w f2)) (slopeCost y f3)) (slopeCost z f4)) (slopeCost d f5)

set_option maxHeartbeats 5000000 in
theorem telescoped_upper {A Bp K P W Y Z D : B} {a b k p w y z d : ℝ}
    (ha : Inside A a) (hb : Inside Bp b) (hk : Inside K k)
    (hp : Inside P p) (hw : Inside W w) (hy : Inside Y y) (hz : Inside Z z) (hd : Inside D d)
    (Hok : stepGuards A Bp K P W Y Z D = true) :
    blendExact a b k p w y z d-blendExact a b k 0 0 0 0 0 ≤
      val (stepCosts A Bp K P W Y Z D).hi := by
  simp only [stepGuards, Bool.and_eq_true, blendGood_spec, and_assoc] at Hok
  rcases Hok with ⟨h₁,h₂,h₃,h₄,h₅⟩
  have C {Box : B} {v h : ℝ} (hv : Inside Box v) := ofConst_sound (h:=h) hv
  have O {h : ℝ} := C (h:=h) inside_zero
  have g₁ := cost_upper hp (blendEval_sound (C ha) (C hb) (C hk) (ofStep_sound hp) O O O O h₁)
  have g₂ := cost_upper hw (blendEval_sound (C ha) (C hb) (C hk) (C hp) (ofStep_sound hw) O O O h₂)
  have g₃ := cost_upper hy (blendEval_sound (C ha) (C hb) (C hk) (C hp) (C hw) (ofStep_sound hy) O O h₃)
  have g₄ := cost_upper hz (blendEval_sound (C ha) (C hb) (C hk) (C hp) (C hw) (C hy) (ofStep_sound hz) O h₄)
  have g₅ := cost_upper hd (blendEval_sound (C ha) (C hb) (C hk) (C hp) (C hw) (C hy) (C hz) (ofStep_sound hd) h₅)
  simp only [stepCosts,steps,add,val_add]
  linarith only [g₁,g₂,g₃,g₄,g₅]

#print axioms telescoped_upper
end SharpIntervals
