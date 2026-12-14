import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Tactic

/-! The finite-dimensional scalar inequalities used by the common-base
Jacobian proof. These do not assume any optimal-map regularity. -/
open Set
open scoped BigOperators
namespace WassersteinHarmonicMapUniqueness
noncomputable section

theorem positive_product_root_mix_one {q : ℕ} (hq : 0 < q)
    (as : Fin q → ℝ) (pos : ∀ i, 0 < as i) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    (1-t)+t*(∏ i, as i)^(1/(q:ℝ)) ≤ (∏ i, ((1-t)+t*as i))^(1/(q:ℝ)) := by
  have q0 : 0 < (q:ℝ) := by exact_mod_cast hq
  let P := ∏ i, as i
  let G := P^(1/(q:ℝ))
  let S := 1-t+t*G
  have P0 : 0 < P := Finset.prod_pos fun i _ ↦ pos i
  have G0 : 0 < G := Real.rpow_pos_of_pos P0 _
  have gPow : G^q = P := by
    rw [show G = _ from rfl,← Real.rpow_mul_natCast P0.le,
      show (1/(q:ℝ))*(q:ℝ) = 1 by field_simp [q0.ne'],Real.rpow_one]
  have S0 : 0 < S := by
    dsimp [S]
    by_cases te : t = 0
    · simp [te]
    · have p := mul_pos (lt_of_le_of_ne ht.1 (Ne.symm te)) G0
      linarith [ht.2]
  let w := t*G/S
  have w0 : 0 ≤ w := div_nonneg (mul_nonneg ht.1 G0.le) S0.le
  have ws : S*w = t*G := by dsimp [w]; field_simp [S0.ne']
  have w1 : 0 ≤ 1-w := by
    apply sub_nonneg.mpr
    apply (div_le_iff₀ S0).mpr
    dsimp [S]
    linarith [ht.2]
  have pt (i : Fin q) : S*(as i/G)^w ≤ (1-t)+t*as i := by
    have am := Real.geom_mean_le_arith_mean2_weighted w1 w0 (show 0 ≤ (1:ℝ) by norm_num)
      (div_nonneg (pos i).le G0.le) (show 1-w+w = 1 by ring)
    simp only [Real.one_rpow,one_mul,mul_one] at am
    have d := mul_le_mul_of_nonneg_left am S0.le
    have v : (S*w)*(as i/G) = t*as i := by rw [ws]; field_simp [G0.ne']; ring
    calc
      _ ≤ S*(1-w+w*(as i/G)) := d
      _ = (S-S*w)+(S*w)*(as i/G) := by ring
      _ = _ := by rw [v,ws]; simp only [S]; ring
  have ratios : (∏ i, as i/G) = 1 := by
    rw [Finset.prod_div_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,gPow]
    exact div_self P0.ne'
  have Pmix : S^q ≤ ∏ i,((1-t)+t*as i) := by
    have h := Finset.prod_le_prod (s:=Finset.univ)
      (fun i _ ↦ mul_nonneg S0.le (Real.rpow_nonneg (div_nonneg (pos i).le G0.le) _))
      (fun i _ ↦ pt i)
    rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
      Real.finset_prod_rpow _ _ (fun i _ ↦ div_nonneg (pos i).le G0.le) _,ratios,Real.one_rpow,mul_one] at h
    exact h
  have RR := Real.rpow_le_rpow (pow_nonneg S0.le _) Pmix (one_div_nonneg.mpr q0.le)
  rw [← Real.rpow_natCast_mul S0.le,show (q:ℝ)*(1/(q:ℝ)) = 1 by field_simp [q0.ne'],Real.rpow_one] at RR
  exact RR

theorem power_jacobian_interpolation {q : ℕ} (hq : 0 < q) {β : ℝ} (b1 : β ≤ 1)
    (bc : (q:ℝ)*(1-β) ≤ 1)
    {a b c t : ℝ} (a0 : 0 ≤ a) (b0 : 0 ≤ b) (c0 : 0 ≤ c) (ht : t ∈ Icc (0:ℝ) 1)
    (d : (1-t)*a^(1/(q:ℝ))+t*b^(1/(q:ℝ)) ≤ c^(1/(q:ℝ))) :
    (1-t)*a^(1-β)+t*b^(1-β) ≤ c^(1-β) := by
  let h := (q:ℝ)*(1-β)
  have h0 : 0 ≤ h := mul_nonneg (by positivity) (sub_nonneg.mpr b1)
  have zeroq : (q:ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have e (x : ℝ) (x0 : 0 ≤ x) : (x^(1/(q:ℝ)))^h = x^(1-β) := by
    rw [← Real.rpow_mul x0,show (1/(q:ℝ))*h = 1-β by dsimp [h]; field_simp [zeroq]]
  have conc := Real.concaveOn_rpow h0 bc
  have A := Real.rpow_nonneg a0 (1/(q:ℝ))
  have B := Real.rpow_nonneg b0 (1/(q:ℝ))
  have hM : 0 ≤ (1-t)*a^(1/(q:ℝ))+t*b^(1/(q:ℝ)) :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) A) (mul_nonneg ht.1 B)
  have cc := conc.2 (show a^(1/(q:ℝ)) ∈ Ici (0:ℝ) from A)
    (show b^(1/(q:ℝ)) ∈ Ici (0:ℝ) from B) (sub_nonneg.mpr ht.2) ht.1 (by ring : 1-t+t = 1)
  change (1-t)*(a^(1/(q:ℝ)))^h+t*(b^(1/(q:ℝ)))^h ≤
    ((1-t)*a^(1/(q:ℝ))+t*b^(1/(q:ℝ)))^h at cc
  rw [e a a0,e b b0] at cc
  exact cc.trans ((Real.rpow_le_rpow hM d h0).trans_eq (e c c0))

#print axioms positive_product_root_mix_one
#print axioms power_jacobian_interpolation
end
end WassersteinHarmonicMapUniqueness
