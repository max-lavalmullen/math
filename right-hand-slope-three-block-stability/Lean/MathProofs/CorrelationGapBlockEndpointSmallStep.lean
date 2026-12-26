import MathProofs.CorrelationGapBlockEndpointSigned
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly
open Matrix
open Finset
noncomputable section
/-- A unique binding contact leaves a nonzero feasible two-ray interval. -/
theorem twoRay_small_step (w a b:Fin 4→ℝ)(j:Fin 4)(T:ℝ)
    (hT:0<T)(ha:0<a j)(Hj:w j=T*a j)
    (Hs:∀i,i≠j→0<w i-T*a i):
    ∃ (eps : ℝ), 0 < eps ∧ (∀ r : ℝ, 0 ≤ r → r ≤ eps →
      let t := T-r*(b j/a j)
      0 ≤ t ∧ ∀ i, 0 ≤ w i-t*a i-r*b i) := by
  let d:=b j/a j
  let e:Fin 4→ℝ:=fun i=>if i=j then 1 else
    (w i-T*a i)/(1+|d*a i-b i|)
  have ep:∀i,0<e i:=by
    intro i
    unfold e
    split_ifs with h
    · norm_num
    · exact div_pos (Hs i h) (by positivity)
  let ε:=min (T/(1+|d|)) (min (e 0) (min (e 1) (min (e 2) (e 3))))
  have ep0:0<ε:=by
    unfold ε
    exact lt_min (div_pos hT (by positivity)) (lt_min (ep 0) (lt_min (ep 1) (lt_min (ep 2) (ep 3))))
  have E:∀i,ε≤e i:=by
    intro i
    fin_cases i <;> unfold ε <;> exact le_trans (min_le_right _ _) (by
      first | exact min_le_left _ _
            | exact le_trans (min_le_right _ _) (min_le_left _ _)
            | exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
            | exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
  refine ⟨ε,ep0,?_⟩
  intro r hr hr'
  change 0≤T-r*d∧∀i,0≤w i-(T-r*d)*a i-r*b i
  constructor
  · have H:=hr'.trans (min_le_left (T/(1+|d|)) (min (e 0) (min (e 1) (min (e 2) (e 3)))))
    have Z: r*(1+|d|)≤T:=(le_div_iff₀ (by positivity)).mp H
    have V:=mul_le_mul_of_nonneg_left (le_abs_self d) hr
    nlinarith only [Z,V,hr]
  · intro i
    by_cases h:i=j
    · subst i
      rw [Hj]
      unfold d
      field_simp [ha.ne'] <;> ring_nf <;> norm_num
    · have X:=hr'.trans (E i)
      change r≤(if i=j then 1 else (w i-T*a i)/(1+|d*a i-b i|)) at X
      rw [if_neg h] at X
      have F:r*(1+|d*a i-b i|)≤w i-T*a i:=(le_div_iff₀ (by positivity)).mp X
      have Q:=mul_le_mul_of_nonneg_left (neg_le_abs (d*a i-b i)) hr
      nlinarith only [F,Q,hr]

#print axioms twoRay_small_step
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly
