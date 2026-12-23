import MathProofs.OrderValueSharpGlobal.Core.DualHinge
namespace OrderValue
noncomputable def thirdTop (B c t q d e k b : ℝ) :=
  min (hingeTop B t q d e 0+e*c-k) (hingeTop B t q d e k+e*c-k*(b+t))

/-- The joint bound eliminates both row-2 and row-3 deficits from the numerical check. -/
theorem dual_rows_bound
    {a b p s E V B₂ B₃ t₂ t₃ q₂ q₃ d₂ d₃ k
      J₁ J₂ J₃ H₁ H₂ H₃ : ℝ}
    (ht₂ : 0 < t₂) (ht₃ : 0 < t₃) (hq₂ : 0 < q₂) (hq₃ : 0 < q₃)
    (hk : 0 ≤ k)
    (E0 : 0 ≤ E) (EB : E ≤ B₂) (W0 : 0 ≤ 1-b+V) (WB : 1-b+V ≤ B₃)
    (hJ₁ : J₁ ≤ s*|E-V|)
    (hJ₂q : J₂ ≤ d₂*((B₂-E)/q₂)) (hJ₂t : J₂ ≤ d₂*(E/t₂))
    (hJ₃q : J₃ ≤ d₃*((B₃-(1-b+V))/q₃)) (hJ₃t : J₃ ≤ d₃*((1-b+V)/t₃))
    (hH₁ : 1+a-p+(1-s)*(E+V)/2 ≤ H₁)
    (hH₂ : 1+t₂+max 0 (E-(B₂-E)/q₂*t₂) ≤ H₂)
    (hH₃ : 1 ≤ H₃) (hH₃' : b+t₃+max 0 (1-b+V-(B₃-(1-b+V))/q₃*t₃) ≤ H₃) :
    let α := k*(1-s)/2
    J₁+J₂+J₃-k*(H₁+H₂+H₃) ≤
      max (hingeTop B₂ t₂ q₂ d₂ (α-s) k + thirdTop B₃ (1-b) t₃ q₃ d₃ (α+s) k b)
          (hingeTop B₂ t₂ q₂ d₂ (α+s) k + thirdTop B₃ (1-b) t₃ q₃ d₃ (α-s) k b)
      -k*(2+a-p+t₂) := by
  let α := k*(1-s)/2
  change _ ≤ max (hingeTop B₂ t₂ q₂ d₂ (α-s) k + thirdTop B₃ (1-b) t₃ q₃ d₃ (α+s) k b)
      (hingeTop B₂ t₂ q₂ d₂ (α+s) k + thirdTop B₃ (1-b) t₃ q₃ d₃ (α-s) k b) - _
  have K := mul_le_mul_of_nonneg_left (add_le_add hH₁ hH₂) hk
  have z : k*(2+a-p+t₂)+α*(E+V)+k*max 0 (E-(B₂-E)/q₂*t₂) ≤ k*(H₁+H₂) := by
    convert K using 1 <;> dsimp [α] <;> ring
  have A := joint_hinge_penalty E0 EB ht₂ hq₂ (e:=α-s) hk hJ₂q hJ₂t
  have B := joint_hinge_penalty E0 EB ht₂ hq₂ (e:=α+s) hk hJ₂q hJ₂t
  have C := third_hinge W0 WB ht₃ hq₃ (c:=1-b) (e:=α+s) hk hJ₃q hJ₃t hH₃ hH₃'
  have D := third_hinge W0 WB ht₃ hq₃ (c:=1-b) (e:=α-s) hk hJ₃q hJ₃t hH₃ hH₃'
  rw [show 1-b+V-(1-b)=V by ring] at C D
  exact dual_hinge_combine hJ₁ z A B C D

#print axioms dual_rows_bound
end OrderValue
