import MathProofs.OrderValueSharpGlobal.Core.Hinge
namespace OrderValue

noncomputable def hingeTop (B t q d e k : ℝ) :=
  max 0 (max (-((e+k)*B)) ((d-e*t)*B/(q+t)))

theorem third_hinge {B W c t q d e k J H b : ℝ}
    (h0 : 0 ≤ W) (hB : W ≤ B) (ht : 0 < t) (hq : 0 < q)
    (hk : 0 ≤ k) (ha : J ≤ d*((B-W)/q)) (hb : J ≤ d*(W/t))
    (hH : 1 ≤ H) (hH' : b+t+max 0 (W-(B-W)/q*t) ≤ H) :
    J-e*(W-c)-k*H ≤
      min (hingeTop B t q d e 0+e*c-k)
          (hingeTop B t q d e k+e*c-k*(b+t)) := by
  apply le_min
  · have A := joint_hinge_penalty h0 hB ht hq (e:=e) (k:=0) le_rfl ha hb
    have K := mul_le_mul_of_nonneg_left hH hk
    simp only [zero_mul,sub_zero] at A
    unfold hingeTop
    linarith only [A,K,show e*(W-c)=e*W-e*c by ring]
  · have A := joint_hinge_penalty h0 hB ht hq (e:=e) hk ha hb
    have K := mul_le_mul_of_nonneg_left hH' hk
    unfold hingeTop
    rw [mul_add] at K
    linarith only [A,K,show e*(W-c)=e*W-e*c by ring]

theorem dual_hinge_combine {s α E V J₁ J₂ J₃ H₁ H₂ H₃ base k : ℝ}
    {A B C D correction₂ : ℝ}
    (hJ₁ : J₁ ≤ s*|E-V|)
    (hH : base+α*(E+V)+k*correction₂ ≤ k*(H₁+H₂))
    (hA : J₂-(α-s)*E-k*correction₂ ≤ A)
    (hB : J₂-(α+s)*E-k*correction₂ ≤ B)
    (hC : J₃-(α+s)*V-k*H₃ ≤ C)
    (hD : J₃-(α-s)*V-k*H₃ ≤ D) :
    J₁+J₂+J₃-k*(H₁+H₂+H₃) ≤ max (A+C) (B+D)-base := by
  rw [mul_add]
  by_cases h : 0 ≤ E-V
  · rw [abs_of_nonneg h,mul_sub] at hJ₁
    have hh := le_max_left (A+C) (B+D)
    linarith only [hJ₁,hH,hA,hC,hh,
      show (α-s)*E=α*E-s*E by ring, show (α+s)*V=α*V+s*V by ring,
      show α*(E+V)=α*E+α*V by ring]
  · rw [abs_of_nonpos (le_of_not_ge h),mul_neg,mul_sub] at hJ₁
    have hh := le_max_right (A+C) (B+D)
    linarith only [hJ₁,hH,hB,hD,hh,
      show (α+s)*E=α*E+s*E by ring, show (α-s)*V=α*V-s*V by ring,
      show α*(E+V)=α*E+α*V by ring]

#print axioms third_hinge
#print axioms dual_hinge_combine
end OrderValue
