import MathProofs.OrderValueSharpGlobal.Core.SharpLocalActual
import MathProofs.OrderValueSharpGlobal.Core.TwoLineGeneral
namespace OrderValue

/-- Rowwise combination which keeps the first-row absolute difference and
the stronger lower bounds on the second and third stopping payoffs. -/
theorem rowwise_general_bridge
    {a b p s S₂ S₃ E V t₂ t₃ d₂ d₃ B q U W k J₁ J₂ J₃ H₁ H₂ H₃ : ℝ}
    (hk : 0 ≤ k) (hs : 0 ≤ s) (ht : 0 < t₂) (hq : 0 < q)
    (hB : 0 ≤ B) (hE0 : 0 ≤ E) (hE1 : E ≤ B)
    (hj₁ : J₁ ≤ s*|E-V|)
    (hj₂a : J₂ ≤ d₂*((B-E)/q)) (hj₂b : J₂ ≤ d₂*(E/t₂))
    (hj₃a : J₃ ≤ d₃*U) (hj₃b : J₃ ≤ d₃*W)
    (hh₁ : 1+a-p+(1-s)*(E+V)/2 ≤ H₁)
    (hh₂a : 1+t₂ ≤ H₂) (hh₂b : 1+E+(1-S₂)*t₂ ≤ H₂)
    (hh₃a : b+t₃ ≤ H₃) (hh₃b : 1+V+(1-S₃)*t₃ ≤ H₃) (hh₃c : 1 ≤ H₃) :
    let α := k*(1-s)/2
    let opt := fun e : ℝ =>
      max 0 (max (-(e*B)) (d₂*B/(q+t₂)-e*(B*t₂/(q+t₂))))
    let J := min (min (d₂*((B-E)/q)) (d₂*(E/t₂))+s*|E-V|-α*(E+V))
      (max (opt (α-s)-(α+s)*V) (opt (α+s)-(α-s)*V))
    let U₃ := min (d₃*U) (d₃*W)
    let L₂ := 1+t₂+max 0 (E-S₂*t₂)
    let L₃ := max 1 (b+t₃+max 0 (1-b+V-S₃*t₃))
    (J₁+J₂+J₃) - k*(H₁+H₂+H₃) ≤ J+U₃-k*(1+a-p+L₂+L₃) := by
  dsimp only
  let α := k*(1-s)/2
  have h₂ : 1+t₂+max 0 (E-S₂*t₂) ≤ H₂ := by
    rw [add_max]
    apply max_le <;> linarith only [hh₂a, hh₂b]
  have h₃ : max 1 (b+t₃+max 0 (1-b+V-S₃*t₃)) ≤ H₃ := by
    apply max_le hh₃c
    rw [add_max]
    apply max_le <;> linarith only [hh₃a, hh₃b]
  have P := first_two_general (α := α) (V := V) hs hB hE0 hE1 ht hq hj₂a hj₂b
  dsimp only at P
  have Q := le_min hj₂a hj₂b
  have U₃ := le_min hj₃a hj₃b
  have A := mul_le_mul_of_nonneg_left hh₁ hk
  have C := mul_le_mul_of_nonneg_left h₂ hk
  have D := mul_le_mul_of_nonneg_left h₃ hk
  have C' : J₁+J₂ - α*(E+V) ≤
      min (min (d₂*((B-E)/q)) (d₂*(E/t₂))+s*|E-V|-α*(E+V))
        (max
          ((max 0 (max (-((α-s)*B)) (d₂*B/(q+t₂)-(α-s)*(B*t₂/(q+t₂)))))-(α+s)*V)
          ((max 0 (max (-((α+s)*B)) (d₂*B/(q+t₂)-(α+s)*(B*t₂/(q+t₂)))))-(α-s)*V)) := by
    apply le_min
    · linarith only [Q,hj₁]
    · linarith only [P,hj₁]
  dsimp only [α] at C'
  nlinarith only [A,C,D,C',U₃]

#print axioms rowwise_general_bridge
end OrderValue
