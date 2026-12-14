import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-! Abstract geometric growth contradiction for a boundary Carleson
estimate. Domain-specific Harnack/depth bounds and a local boundary
contraction must still supply the growth step. -/
open Set Metric Filter
open scoped Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section

set_option maxHeartbeats 900000 in
theorem bounded_values_exclude_local_power_growth {X : Type*} [PseudoMetricSpace X]
    {S : Set X} {y : X} {r L γ β C U : ℝ} {v : X → ℝ}
    (hr : 0 < r) (hL : 0 < L) (hγ : 1 < γ) (hβ : 0 < β) (hC : 0 ≤ C)
    (scale : C*L^(-β) ≤ r*(1-γ^(-β)))
    (bounded : ∀ x ∈ S, dist x y < 2*r → v x ≤ U)
    (grow : ∀ x ∈ S, dist x y < 2*r → L < v x →
      ∃ z ∈ S, dist z x ≤ C*(v x)^(-β) ∧ γ*v x ≤ v z) :
    ∀ x ∈ S, dist x y ≤ r → v x ≤ L := by
  classical
  intro x hx hxy
  by_contra! bad
  let ρ := γ^(-β)
  have hγ0 : 0 < γ := zero_lt_one.trans hγ
  have ρ0 : 0 < ρ := Real.rpow_pos_of_pos hγ0 _
  have ρ1 : ρ < 1 := by
    change γ^(-β) < 1
    have t := Real.rpow_lt_rpow_of_exponent_lt hγ (neg_lt_zero.mpr hβ)
    simpa only [Real.rpow_zero] using t
  let chooseNext (z : X) : X :=
    if h : z ∈ S ∧ dist z y < 2*r ∧ L < v z then Classical.choose (grow z h.1 h.2.1 h.2.2) else z
  have step {z : X} (hz : z ∈ S) (hd : dist z y < 2*r) (hv : L < v z) :
      chooseNext z ∈ S ∧ dist (chooseNext z) z ≤ C*(v z)^(-β) ∧ γ*v z ≤ v (chooseNext z) := by
    have h : z ∈ S ∧ dist z y < 2*r ∧ L < v z := ⟨hz,hd,hv⟩
    simpa only [chooseNext,dif_pos h] using Classical.choose_spec (grow z hz hd hv)
  let z : ℕ → X := fun n ↦ Nat.rec (motive:=fun _ ↦ X) x (fun _ a ↦ chooseNext a) n
  have nz (n : ℕ) : 0 < γ^n := pow_pos hγ0 _
  have gp (n : ℕ) : 1 ≤ γ^n := one_le_pow₀ hγ.le
  have is (n : ℕ) : z n ∈ S ∧ γ^n*v x ≤ v (z n) ∧ dist (z n) x ≤ r*(1-ρ^n) := by
    induction n with
    | zero => simp [z,hx]
    | succ n ih =>
      have near : dist (z n) y < 2*r := by
        have D := dist_triangle (z n) x y
        have P : 0 < r*ρ^n := mul_pos hr (pow_pos ρ0 _)
        nlinarith [ih.2.2]
      have hvn : L < v (z n) := by
        have H := mul_le_mul_of_nonneg_right (gp n) (hL.trans bad).le
        rw [one_mul] at H
        exact bad.trans_le (H.trans ih.2.1)
      obtain ⟨mem,dis,amp⟩ := step ih.1 near hvn
      change chooseNext (z n) ∈ S ∧ γ^(n+1)*v x ≤ v (chooseNext (z n)) ∧
        dist (chooseNext (z n)) x ≤ r*(1-ρ^(n+1))
      refine ⟨mem,?_,?_⟩
      · rw [show γ^(n+1)*v x = γ*(γ^n*v x) by rw [pow_succ]; ring]
        exact (mul_le_mul_of_nonneg_left ih.2.1 hγ0.le).trans amp
      · have low : γ^n*L ≤ v (z n) :=
          (mul_le_mul_of_nonneg_left bad.le (nz n).le).trans ih.2.1
        have inv_le : (v (z n))^(-β) ≤ (γ^n*L)^(-β) :=
          Real.rpow_le_rpow_of_exponent_nonpos (mul_pos (nz n) hL) low (neg_nonpos.mpr hβ.le)
        have e : (γ^n*L)^(-β) = ρ^n*L^(-β) := by
          rw [Real.mul_rpow (nz n).le hL.le,← Real.rpow_natCast γ n,← Real.rpow_mul hγ0.le,
            mul_comm (n:ℝ) (-β),Real.rpow_mul hγ0.le,Real.rpow_natCast]
        have D : dist (chooseNext (z n)) (z n) ≤ (r*(1-ρ))*ρ^n := by
          calc
            _ ≤ C*(v (z n))^(-β) := dis
            _ ≤ C*(γ^n*L)^(-β) := mul_le_mul_of_nonneg_left inv_le hC
            _ = (C*L^(-β))*ρ^n := by rw [e]; ring
            _ ≤ _ := mul_le_mul_of_nonneg_right scale (pow_nonneg ρ0.le _)
        calc
          _ ≤ dist (chooseNext (z n)) (z n) + dist (z n) x := dist_triangle _ _ _
          _ ≤ (r*(1-ρ))*ρ^n + r*(1-ρ^n) := add_le_add D ih.2.2
          _ = _ := by rw [pow_succ]; ring
  have bn (n : ℕ) : γ^n*v x ≤ U := by
    have H := is n
    have near : dist (z n) y < 2*r := by
      have D := dist_triangle (z n) x y
      have P : 0 < r*ρ^n := mul_pos hr (pow_pos ρ0 _)
      nlinarith [H.2.2]
    exact H.2.1.trans (bounded (z n) H.1 near)
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (U/(v x)) hγ
  exact (not_lt_of_ge (bn n)) ((div_lt_iff₀ (hL.trans bad)).mp hn)

#print axioms bounded_values_exclude_local_power_growth
end
end WassersteinHarmonicMapUniqueness
