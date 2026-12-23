import MathProofs.OrderValueFourBernoulli.EqualFourLocalFormulas
import MathProofs.OrderValueFourBernoulli.EqualFourWitness
namespace OrderValue
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

def eq4FV (e p q : ℝ) : ℝ := q*(4-p-e)-2
def eq4FullH (e p q : ℝ) : ℝ := h4F (eq4BernW e) (eq4BernW p) (eq4BernW q) eq4D
def eq4FullR (e p q : ℝ) : ℝ := r4F (eq4BernW e) (eq4BernW p) (eq4BernW q) eq4D

theorem eq4_patch_trilinear (a b c d A B C D e p q : ℝ)
    (he : 0≤e) (he' : e≤1/32)
    (hp : (53:ℝ)/64≤p) (hp' : p≤55/64)
    (hq : (39:ℝ)/64≤q) (hq' : q≤42/64)
    (h00 : 0≤a+b*(53/64)+c*(39/64)+d*(53/64)*(39/64))
    (h10 : 0≤a+b*(55/64)+c*(39/64)+d*(55/64)*(39/64))
    (h01 : 0≤a+b*(53/64)+c*(42/64)+d*(53/64)*(42/64))
    (h11 : 0≤a+b*(55/64)+c*(42/64)+d*(55/64)*(42/64))
    (k00 : 0≤(a+A/32)+(b+B/32)*(53/64)+(c+C/32)*(39/64)+(d+D/32)*(53/64)*(39/64))
    (k10 : 0≤(a+A/32)+(b+B/32)*(55/64)+(c+C/32)*(39/64)+(d+D/32)*(55/64)*(39/64))
    (k01 : 0≤(a+A/32)+(b+B/32)*(53/64)+(c+C/32)*(42/64)+(d+D/32)*(53/64)*(42/64))
    (k11 : 0≤(a+A/32)+(b+B/32)*(55/64)+(c+C/32)*(42/64)+(d+D/32)*(55/64)*(42/64)) :
    0≤a+b*p+c*q+d*p*q+e*(A+B*p+C*q+D*p*q) := by
  have L := eq4_patch_bilinear a b c d p q hp hp' hq hq' h00 h10 h01 h11
  have U := eq4_patch_bilinear (a+A/32) (b+B/32) (c+C/32) (d+D/32) p q hp hp' hq hq' k00 k10 k01 k11
  have N0 := mul_nonneg (show 0≤1-32*e by linarith) L
  have N1 := mul_nonneg (show 0≤32*e by positivity) U
  nlinarith only [N0,N1]


#print axioms eq4_patch_trilinear
end
end OrderValue
