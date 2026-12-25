import MathProofs.OrderValueHeterogeneousSure.RepeatedActual
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
noncomputable section

def slope (m j k:ℝ):ℝ:=(4*m+6)*(2*m+1-j-k)-(5*m+10)*j*k

theorem slope_antitone {m j k l:ℝ}(m0:0≤m)(j0:0≤j)(kl:k≤l):
    slope m j l≤slope m j k:=by
  unfold slope
  nlinarith only [mul_nonneg (sub_nonneg.mpr kl) (show 0≤4*m+6+(5*m+10)*j by positivity)]

theorem compare_cutoffs (m j k:ℕ)(jm:j≤m)(km:k≤m)
    (sgn:0≤((j:ℝ)-k)*slope (m:ℝ) (j:ℝ) (k:ℝ)):
    loss m k≤loss m j:=by
  rw [loss_closed _ _ km,loss_closed _ _ jm]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have E:((j:ℝ)*(2*(m:ℝ)-(j:ℝ)+1))*(((m+1:ℕ):ℝ)*((5*(m:ℝ)+10)*(k:ℝ)+4*(m:ℝ)+6))-
        ((k:ℝ)*(2*(m:ℝ)-(k:ℝ)+1))*(((m+1:ℕ):ℝ)*((5*(m:ℝ)+10)*(j:ℝ)+4*(m:ℝ)+6))=
        ((m+1:ℕ):ℝ)*(((j:ℝ)-k)*slope (m:ℝ) (j:ℝ) (k:ℝ)):=by unfold slope;ring
  have H:=mul_nonneg (by positivity:0≤((m+1:ℕ):ℝ)) sgn
  linarith only [E,H]

/-- Neighboring integer signs suffice for a global discrete maximum. -/
theorem cutoff_max_from_neighbors (m j k:ℕ)(jm:j≤m)(km:k≤m)
    (L:0≤slope (m:ℝ) (j:ℝ) ((j:ℝ)-1))
    (R:slope (m:ℝ) (j:ℝ) ((j:ℝ)+1)≤0):
    loss m k≤loss m j:=by
  apply compare_cutoffs m j k jm km
  rcases lt_trichotomy k j with h|h|h
  · have K0:(k:ℝ)+1≤(j:ℝ):=by exact_mod_cast (show k+1≤j by omega)
    have K:(k:ℝ)≤(j:ℝ)-1:=by linarith
    have S:=slope_antitone (m:=m) (j:=j) (by positivity) (by positivity) K
    have d:0≤(j:ℝ)-k:=by linarith
    exact mul_nonneg d (L.trans S)
  · subst k;simp
  · have K:(j:ℝ)+1≤(k:ℝ):=by exact_mod_cast (show j+1≤k by omega)
    have S:=slope_antitone (m:=m) (j:=j) (by positivity) (by positivity) K
    have d:(j:ℝ)-k≤0:=by linarith
    exact mul_nonneg_of_nonpos_of_nonpos d (S.trans R)

#print axioms cutoff_max_from_neighbors
end
end StrongAverage
end HeterogeneousSure
end OrderValue
