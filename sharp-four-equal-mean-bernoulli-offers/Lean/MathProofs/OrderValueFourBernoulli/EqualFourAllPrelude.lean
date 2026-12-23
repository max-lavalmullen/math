import MathProofs.OrderValueFourBernoulli.EqualFourFullPrelude
namespace OrderValue
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

def eq4UZ (z p q : ℝ) : ℝ := p*(3-q+z)-2
def eq4AllH (e p q z : ℝ) : ℝ := h4F (eq4BernW e) (eq4BernW p) (eq4BernW q) (eq4BernW (1-z))
def eq4AllR (e p q z : ℝ) : ℝ := r4F (eq4BernW e) (eq4BernW p) (eq4BernW q) (eq4BernW (1-z))

theorem eq4_patch_quadlinear (a b c d A B C D aZ bZ cZ dZ AZ BZ CZ DZ e p q z : ℝ)
    (he : 0≤e) (he' : e≤1/32)
    (hp : (53:ℝ)/64≤p) (hp' : p≤55/64)
    (hq : (39:ℝ)/64≤q) (hq' : q≤42/64)
    (hz : 0≤z) (hz' : z≤1/32)
    (h0 : 0≤a+b*(53/64)+c*(39/64)+d*(53/64)*(39/64)+(0)*(A+B*(53/64)+C*(39/64)+D*(53/64)*(39/64)))
    (h1 : 0≤a+b*(55/64)+c*(39/64)+d*(55/64)*(39/64)+(0)*(A+B*(55/64)+C*(39/64)+D*(55/64)*(39/64)))
    (h2 : 0≤a+b*(53/64)+c*(42/64)+d*(53/64)*(42/64)+(0)*(A+B*(53/64)+C*(42/64)+D*(53/64)*(42/64)))
    (h3 : 0≤a+b*(55/64)+c*(42/64)+d*(55/64)*(42/64)+(0)*(A+B*(55/64)+C*(42/64)+D*(55/64)*(42/64)))
    (h4 : 0≤a+b*(53/64)+c*(39/64)+d*(53/64)*(39/64)+(1/32)*(A+B*(53/64)+C*(39/64)+D*(53/64)*(39/64)))
    (h5 : 0≤a+b*(55/64)+c*(39/64)+d*(55/64)*(39/64)+(1/32)*(A+B*(55/64)+C*(39/64)+D*(55/64)*(39/64)))
    (h6 : 0≤a+b*(53/64)+c*(42/64)+d*(53/64)*(42/64)+(1/32)*(A+B*(53/64)+C*(42/64)+D*(53/64)*(42/64)))
    (h7 : 0≤a+b*(55/64)+c*(42/64)+d*(55/64)*(42/64)+(1/32)*(A+B*(55/64)+C*(42/64)+D*(55/64)*(42/64)))
    (k0 : 0≤(a+aZ/32)+(b+bZ/32)*(53/64)+(c+cZ/32)*(39/64)+(d+dZ/32)*(53/64)*(39/64)+(0)*((A+AZ/32)+(B+BZ/32)*(53/64)+(C+CZ/32)*(39/64)+(D+DZ/32)*(53/64)*(39/64)))
    (k1 : 0≤(a+aZ/32)+(b+bZ/32)*(55/64)+(c+cZ/32)*(39/64)+(d+dZ/32)*(55/64)*(39/64)+(0)*((A+AZ/32)+(B+BZ/32)*(55/64)+(C+CZ/32)*(39/64)+(D+DZ/32)*(55/64)*(39/64)))
    (k2 : 0≤(a+aZ/32)+(b+bZ/32)*(53/64)+(c+cZ/32)*(42/64)+(d+dZ/32)*(53/64)*(42/64)+(0)*((A+AZ/32)+(B+BZ/32)*(53/64)+(C+CZ/32)*(42/64)+(D+DZ/32)*(53/64)*(42/64)))
    (k3 : 0≤(a+aZ/32)+(b+bZ/32)*(55/64)+(c+cZ/32)*(42/64)+(d+dZ/32)*(55/64)*(42/64)+(0)*((A+AZ/32)+(B+BZ/32)*(55/64)+(C+CZ/32)*(42/64)+(D+DZ/32)*(55/64)*(42/64)))
    (k4 : 0≤(a+aZ/32)+(b+bZ/32)*(53/64)+(c+cZ/32)*(39/64)+(d+dZ/32)*(53/64)*(39/64)+(1/32)*((A+AZ/32)+(B+BZ/32)*(53/64)+(C+CZ/32)*(39/64)+(D+DZ/32)*(53/64)*(39/64)))
    (k5 : 0≤(a+aZ/32)+(b+bZ/32)*(55/64)+(c+cZ/32)*(39/64)+(d+dZ/32)*(55/64)*(39/64)+(1/32)*((A+AZ/32)+(B+BZ/32)*(55/64)+(C+CZ/32)*(39/64)+(D+DZ/32)*(55/64)*(39/64)))
    (k6 : 0≤(a+aZ/32)+(b+bZ/32)*(53/64)+(c+cZ/32)*(42/64)+(d+dZ/32)*(53/64)*(42/64)+(1/32)*((A+AZ/32)+(B+BZ/32)*(53/64)+(C+CZ/32)*(42/64)+(D+DZ/32)*(53/64)*(42/64)))
    (k7 : 0≤(a+aZ/32)+(b+bZ/32)*(55/64)+(c+cZ/32)*(42/64)+(d+dZ/32)*(55/64)*(42/64)+(1/32)*((A+AZ/32)+(B+BZ/32)*(55/64)+(C+CZ/32)*(42/64)+(D+DZ/32)*(55/64)*(42/64))) :
    0≤a+b*(p)+c*(q)+d*(p)*(q)+(e)*(A+B*(p)+C*(q)+D*(p)*(q))+z*(aZ+bZ*(p)+cZ*(q)+dZ*(p)*(q)+(e)*(AZ+BZ*(p)+CZ*(q)+DZ*(p)*(q))) := by
  have L := eq4_patch_trilinear a b c d A B C D e p q he he' hp hp' hq hq'
    (by linarith only [h0]) (by linarith only [h1]) (by linarith only [h2]) (by linarith only [h3]) (by linarith only [h4]) (by linarith only [h5]) (by linarith only [h6]) (by linarith only [h7])
  have U := eq4_patch_trilinear (a+aZ/32) (b+bZ/32) (c+cZ/32) (d+dZ/32) (A+AZ/32) (B+BZ/32) (C+CZ/32) (D+DZ/32) e p q he he' hp hp' hq hq'
    (by linarith only [k0]) (by linarith only [k1]) (by linarith only [k2]) (by linarith only [k3]) (by linarith only [k4]) (by linarith only [k5]) (by linarith only [k6]) (by linarith only [k7])
  have N0 := mul_nonneg (show 0≤1-32*z by linarith) L
  have N1 := mul_nonneg (show 0≤32*z by positivity) U
  nlinarith only [N0,N1]


#print axioms eq4_patch_quadlinear
end
end OrderValue
