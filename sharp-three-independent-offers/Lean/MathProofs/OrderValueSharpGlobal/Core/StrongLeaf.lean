import MathProofs.OrderValueSharpGlobal.Core.RCaps
namespace SharpIntervals
open OrderValue

def jBand (I : RInputs) (YY K : B) : B :=
  let alpha := mul (mul K (sub uno I.s)) haf
  let e := sub alpha I.s
  let ep := add alpha I.s
  let den := add I.q I.t2
  let peak := div (mul I.d2 I.dom) den
  let station := div (mul I.dom I.t2) den
  let opt := fun z => sup zer (sup (neg (mul z I.dom)) (sub peak (mul z station)))
  let j2 := inf (mul I.d2 I.S2) (mul I.d2 (div I.E I.t2))
  let direct := sub (add j2 (mul I.s (absBox (sub I.E I.V)))) (mul alpha (add I.E I.V))
  let best := sup (sub (opt e) (mul ep I.V)) (sub (opt ep) (mul e I.V))
  let loose := looseInterval I.d2 I.E I.V I.dom I.q I.t2 I.s alpha I.S2
  let first := min direct.hi (min best.hi loose.hi)
  let two := rat 2 1
  let thirdB := cut (mul (sub two (div (mul two YY) I.t3)) I.loss) (mul (div I.d3 I.t3) I.loss)
  let third := inf (mul I.d3 I.S3) thirdB
  let h2 := add (add uno I.t2) (sup zer (sub I.E (mul I.S2 I.t2)))
  let h3 := sup uno (add (add I.b I.t3) (sup zer (sub (add (sub uno I.b) I.V) (mul I.S3 I.t3))))
  sub (add ⟨first,first⟩ third) (mul K (add (add (sub (add uno I.A) I.p) h2) h3))

def rationalK : B := rat 1769950275 10000000000
def strongLeaf (C : CapsRegion) : Bool :=
  let I := rInputs C
  rGuards I && decide ((jBand I (capBoxes C).Y rationalK).hi ≤ 0)

/-- A strict upper bound from three independent controls of the first two rows,
the paired expression for the third gain, and lower payoff bounds for all rows. -/
theorem jBand_upper {I : RInputs} {YY K : B}
    {a b p E V s S₂ S₃ t₂ t₃ d₂ d₃ D q loss k Y J₁ J₂ J₃ H₁ H₂ H₃ : ℝ}
    (ha : Inside I.A a) (hb : Inside I.b b) (hp : Inside I.p p)
    (hE : Inside I.E E) (hV : Inside I.V V) (hs : Inside I.s s)
    (hS₂ : Inside I.S2 S₂) (hS₃ : Inside I.S3 S₃) (ht₂ : Inside I.t2 t₂)
    (ht₃ : Inside I.t3 t₃) (hd₂ : Inside I.d2 d₂) (hd₃ : Inside I.d3 d₃)
    (hB : Inside I.dom D) (hq : Inside I.q q) (hL : Inside I.loss loss)
    (hk : Inside K k) (hY : Inside YY Y)
    (q0 : 0 < I.q.lo) (t20 : 0 < I.t2.lo) (t30 : 0 < I.t3.lo) (den0 : 0 < (add I.q I.t2).lo)
    (k0 : 0 ≤ k) (s0 : 0 ≤ s) (e0 : 0 ≤ E) (v0 : 0 ≤ V) (eD : E ≤ D)
    (s2eq : S₂ = (D-E)/q) (d3eq : d₃ = 2*t₃-2*Y)
    (j1 : J₁ ≤ s*|E-V|) (j2a : J₂ ≤ d₂*S₂) (j2b : J₂ ≤ d₂*(E/t₂))
    (j3a : J₃ ≤ d₃*S₃) (j3b : J₃ ≤ d₃*(loss/t₃))
    (hh1 : 1+a-p+(1-s)*(E+V)/2 ≤ H₁)
    (hh2a : 1+t₂ ≤ H₂) (hh2b : 1+E+(1-S₂)*t₂ ≤ H₂)
    (hh3a : b+t₃ ≤ H₃) (hh3b : 1+V+(1-S₃)*t₃ ≤ H₃) (hh3c : 1 ≤ H₃) :
    (J₁+J₂+J₃)-k*(H₁+H₂+H₃) ≤ val (jBand I YY K).hi := by
  unfold jBand
  dsimp only
  let α := k*(1-s)*(1/2)
  have alpha := mul_sound (mul_sound hk (sub_sound inside_uno hs)) inside_haf
  have e := sub_sound alpha hs
  have ep := add_sound alpha hs
  have den := add_sound hq ht₂
  have peak := div_sound (mul_sound hd₂ hB) den den0
  have station := div_sound (mul_sound hB ht₂) den den0
  have op {A : B} {r : ℝ} (H : Inside A r) :=
    sup_sound inside_zer (sup_sound (neg_sound (mul_sound H hB)) (sub_sound peak (mul_sound H station)))
  have jj₂ := inf_sound (mul_sound hd₂ hS₂) (mul_sound hd₂ (div_sound hE ht₂ t20))
  have act := sub_sound (add_sound jj₂ (mul_sound hs (abs_sound (sub_sound hE hV)))) (mul_sound alpha (add_sound hE hV))
  have opt := sup_sound (sub_sound (op e) (mul_sound ep hV)) (sub_sound (op ep) (mul_sound e hV))
  have P := first_two_general (V:=V) (α:=α) s0 (e0.trans eD) e0 eD
    (inside_positive ht₂ t20) (inside_positive hq q0) (by rwa [← s2eq]) j2b
  dsimp only at P
  have dir := (show J₁+J₂-α*(E+V) ≤
    min (d₂*S₂) (d₂*(E/t₂))+s*|E-V|-α*(E+V) by linarith only [le_min j2a j2b,j1]).trans act.2
  have oneRow : J₁+J₂-α*(E+V) ≤ J₂+s*|E-V|-α*(E+V) := by linarith only [j1]
  have Bst := oneRow.trans (P.trans opt.2)
  have L := looseInterval_upper hd₂ hE hV hB hq ht₂ hs alpha hS₂ t20 q0 den0 e0 v0 s0 s2eq j2a j2b
  have L' := oneRow.trans L
  have JJ := le_min dir (le_min Bst L')
  rw [←val_min,←val_min] at JJ
  have two : Inside (rat 2 1) 2 := by simpa using contains_rat 2 1 (by decide)
  have realEq : (2-2*Y/t₃)*loss = (d₃/t₃)*loss := by
    have g : t₃ ≠ 0 := (inside_positive ht₃ t30).ne'
    rw [d3eq]
    field_simp [g]
  have jj3A := mul_sound hd₃ hS₃
  have jj3B := mul_sound (div_sound hd₃ ht₃ t30) hL
  have jj3C := mul_sound (sub_sound two (div_sound (mul_sound two hY) ht₃ t30)) hL
  rw [realEq] at jj3C
  have J3 := le_min (j3a.trans jj3A.2) ((by
    convert j3b using 1 <;> simp only [div_eq_mul_inv] <;> ring :
      J₃ ≤ (d₃/t₃)*loss).trans (cut_sound jj3C jj3B).2)
  rw [←val_min] at J3
  have H2 : 1+t₂+max 0 (E-S₂*t₂) ≤ H₂ := by
    rw [add_max]
    apply max_le <;> linarith only [hh2a,hh2b]
  have H3 : max 1 (b+t₃+max 0 (1-b+V-S₃*t₃)) ≤ H₃ := by
    apply max_le hh3c
    rw [add_max]
    apply max_le <;> linarith only [hh3a,hh3b]
  have ee2 := add_sound (add_sound inside_uno ht₂) (sup_sound inside_zer (sub_sound hE (mul_sound hS₂ ht₂)))
  have ee3 := sup_sound inside_uno (add_sound (add_sound hb ht₃)
    (sup_sound inside_zer (sub_sound (add_sound (sub_sound inside_uno hb) hV) (mul_sound hS₃ ht₃))))
  have HL := mul_sound hk (add_sound (add_sound (sub_sound (add_sound inside_uno ha) hp) ee2) ee3)
  have HSum := mul_le_mul_of_nonneg_left hh1 k0
  have HSum2 := mul_le_mul_of_nonneg_left H2 k0
  have HSum3 := mul_le_mul_of_nonneg_left H3 k0
  have lowHs : k*(1+a-p+(1+t₂+max 0 (E-S₂*t₂))+
      max 1 (b+t₃+max 0 (1-b+V-S₃*t₃)))+α*(E+V) ≤ k*(H₁+H₂+H₃) := by
    dsimp only [α]
    nlinarith only [HSum,HSum2,HSum3]
  have mainLo : (J₁+J₂+J₃)-k*(H₁+H₂+H₃) ≤
      (J₁+J₂-α*(E+V))+J₃-k*(1+a-p+(1+t₂+max 0 (E-S₂*t₂))+
      max 1 (b+t₃+max 0 (1-b+V-S₃*t₃))) := by
    linarith only [lowHs]
  apply mainLo.trans
  have Z := sub_le_sub (add_le_add JJ J3) HL.1
  simpa only [sub,add,neg,val_add,val_neg,sub_eq_add_neg] using Z

#print axioms jBand_upper
end SharpIntervals
