import MathProofs.OrderValueSharpGlobal.Core.DualRows
import MathProofs.OrderValueSharpGlobal.Core.StrongLeaf
namespace SharpIntervals
open OrderValue

def hingeBand (B₀ t q d e k : B) : B :=
  sup zer (sup (neg (mul (add e k) B₀))
    (div (mul (sub d (mul e t)) B₀) (add q t)))

theorem hingeBand_sound {B₀ t q d e k : B} {B₁ t₁ q₁ d₁ e₁ k₁ : ℝ}
    (hB : Inside B₀ B₁) (ht : Inside t t₁) (hq : Inside q q₁)
    (hd : Inside d d₁) (he : Inside e e₁) (hk : Inside k k₁) (g : 0 < (add q t).lo) :
    Inside (hingeBand B₀ t q d e k) (hingeTop B₁ t₁ q₁ d₁ e₁ k₁) :=
  sup_sound inside_zer (sup_sound (neg_sound (mul_sound (add_sound he hk) hB))
    (div_sound (mul_sound (sub_sound hd (mul_sound he ht)) hB) (add_sound hq ht) g))

def thirdBand (B₃ c t q d e k b : B) : B :=
  inf (sub (add (hingeBand B₃ t q d e zer) (mul e c)) k)
      (sub (add (hingeBand B₃ t q d e k) (mul e c)) (mul k (add b t)))

theorem thirdBand_sound {B₃ c t q d e k b : B} {B₁ c₁ t₁ q₁ d₁ e₁ k₁ b₁ : ℝ}
    (hB : Inside B₃ B₁) (hc : Inside c c₁) (ht : Inside t t₁) (hq : Inside q q₁)
    (hd : Inside d d₁) (he : Inside e e₁) (hk : Inside k k₁) (hb : Inside b b₁)
    (g : 0 < (add q t).lo) :
    Inside (thirdBand B₃ c t q d e k b) (thirdTop B₁ c₁ t₁ q₁ d₁ e₁ k₁ b₁) :=
  inf_sound
    (sub_sound (add_sound (hingeBand_sound hB ht hq hd he inside_zer g) (mul_sound he hc)) hk)
    (sub_sound (add_sound (hingeBand_sound hB ht hq hd he hk g) (mul_sound he hc))
      (mul_sound hk (add_sound hb ht)))

def dualBand (I : RInputs) (ZZ K : B) : B :=
  let α := mul (mul K (sub uno I.s)) haf
  let e := sub α I.s
  let f := add α I.s
  let B₃ := add (add I.cb I.gap) ZZ
  let H := fun u => hingeBand I.dom I.t2 I.q I.d2 u K
  let T := fun u => thirdBand B₃ I.cb I.t3 I.gap I.d3 u K I.b
  sub (sup (add (H e) (T f)) (add (H f) (T e)))
    (mul K (add (sub (add (rat 2 1) I.A) I.p) I.t2))

theorem dualBand_sound {I : RInputs} {ZZ K : B}
    {a b p s B₂ B₃ t₂ t₃ q₂ q₃ d₂ d₃ k Z : ℝ}
    (ha : Inside I.A a) (hb : Inside I.b b) (hp : Inside I.p p) (hs : Inside I.s s)
    (hB : Inside I.dom B₂) (hZ : Inside ZZ Z) (hC : Inside I.cb (1-b))
    (ht₂ : Inside I.t2 t₂) (ht₃ : Inside I.t3 t₃)
    (hq₂ : Inside I.q q₂) (hq₃ : Inside I.gap q₃)
    (hd₂ : Inside I.d2 d₂) (hd₃ : Inside I.d3 d₃) (hk : Inside K k)
    (g₂ : 0 < (add I.q I.t2).lo) (g₃ : 0 < (add I.gap I.t3).lo)
    (BZ : B₃ = 1-b+q₃+Z) :
    let α := k*(1-s)/2
    Inside (dualBand I ZZ K)
      (max (hingeTop B₂ t₂ q₂ d₂ (α-s) k + thirdTop B₃ (1-b) t₃ q₃ d₃ (α+s) k b)
           (hingeTop B₂ t₂ q₂ d₂ (α+s) k + thirdTop B₃ (1-b) t₃ q₃ d₃ (α-s) k b)
       -k*(2+a-p+t₂)) := by
  dsimp only [dualBand]
  have al := mul_sound (mul_sound hk (sub_sound inside_uno hs)) inside_haf
  rw [show k*(1-s)*(1/2)=k*(1-s)/2 by ring] at al
  have e := sub_sound al hs
  have f := add_sound al hs
  have BB := add_sound (add_sound hC hq₃) hZ
  rw [←BZ] at BB
  have H {u : B} {v : ℝ} (h : Inside u v) := hingeBand_sound hB ht₂ hq₂ hd₂ h hk g₂
  have T {u : B} {v : ℝ} (h : Inside u v) := thirdBand_sound BB hC ht₃ hq₃ hd₃ h hk hb g₃
  have two : Inside (rat 2 1) 2 := by simpa using contains_rat 2 1 (by decide)
  exact sub_sound (sup_sound (add_sound (H e) (T f)) (add_sound (H f) (T e)))
    (mul_sound hk (add_sound (sub_sound (add_sound two ha) hp) ht₂))

#print axioms hingeBand_sound
#print axioms thirdBand_sound
#print axioms dualBand_sound
end SharpIntervals
