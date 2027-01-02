import MathProofs.DecisionDispatchBiasedEventualUpper
namespace DecisionDispatch
open Finset Filter Topology
noncomputable section
variable {Ω:Type} [Fintype Ω]
def biasedSpectralWeight {n:ℕ} (p:ℝ) (s:ℕ) (μ:Ω → ℝ) (F:Ω → Fin n → Bool) (ω:Ω):ℝ:=
  μ ω*(centeredMonic p s (F ω))^2/(n:ℝ)^s
theorem biased_spectral_weight_mass (p:ℝ) (s k n:ℕ) (hp:0 ≤ p) (hp1:p ≤ 1) (hn:0<n)
    (μ:Ω → ℝ) (F:Ω → Fin n → Bool) (mn:∀ ω,0 ≤ μ ω) (ms:∑ ω,μ ω=1)
    (M:biasedMoments p μ F k) (hk:2*s ≤ k):
    (∀ ω,0 ≤ biasedSpectralWeight p s μ F ω) ∧
    (∑ ω,biasedSpectralWeight p s μ F ω) ≤ (s.factorial:ℝ)*(p*(1-p))^s:=by
  have N:0<(n:ℝ):=by exact_mod_cast hn
  have v:0 ≤ p*(1-p):=mul_nonneg hp (sub_nonneg.mpr hp1)
  have fr:0<(s.factorial:ℝ):=by positivity
  refine ⟨fun ω=>div_nonneg (mul_nonneg (mn ω) (sq_nonneg _)) (pow_nonneg N.le _),?_⟩
  unfold biasedSpectralWeight
  rw [←sum_div,biased_monic_norm p μ F k s ms M hk,Fintype.card_fin]
  have Q:(Nat.choose n s:ℝ) ≤ (n:ℝ)^s/(s.factorial:ℝ):=Nat.choose_le_pow_div (α:=ℝ) s n
  calc
    _=(Nat.choose n s:ℝ)*((s.factorial:ℝ)^2*(p*(1-p))^s)/(n:ℝ)^s:=by ring
    _ ≤ ((n:ℝ)^s/(s.factorial:ℝ))*((s.factorial:ℝ)^2*(p*(1-p))^s)/(n:ℝ)^s:=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right Q (by positivity)) (by positivity)
    _=_:=by field_simp [fr.ne',N.ne'];ring
theorem biased_spectral_weight_tilt (p:ℝ) (s k n:ℕ) (hn:0<n) (hs:s ≤ n)
    (μ:Ω → ℝ) (F:Ω → Fin n → Bool) (ms:∑ ω,μ ω=1)
    (M:biasedMoments p μ F k) (hk:2*(s+1)+1 ≤ k):
    ∑ ω,biasedSpectralWeight p (s+1) μ F ω*centeredFraction p (F ω)=
    ((1-2*p)*(s+1:ℕ)/(n:ℝ))*(∑ ω,biasedSpectralWeight p (s+1) μ F ω):=by
  have N:0<(n:ℝ):=by exact_mod_cast hn
  unfold biasedSpectralWeight centeredFraction
  simp only [Fintype.card_fin]
  rw [←sum_div]
  calc
    _=(∑ ω,μ ω*centeredSum p (F ω)*(centeredMonic p (s+1) (F ω))^2)/((n:ℝ)^(s+1)*(n:ℝ)):=by
      rw [sum_div]
      apply sum_congr rfl
      intro ω _
      ring
    _=_:=by
      rw [biased_monic_tilted_norm p μ F k s ms M hk (by simpa using hs),
        biased_monic_norm p μ F k (s+1) ms M (by omega),Fintype.card_fin]
      ring
#print axioms biased_spectral_weight_mass
#print axioms biased_spectral_weight_tilt
end
end DecisionDispatch
