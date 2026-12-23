import MathProofs.WassersteinRigidDomainReplacement
import MathProofs.WassersteinScaledSmoothGraph
import Mathlib.Analysis.SpecificLimits.Basic

open Set Metric Filter
open scoped Topology ContDiff NNReal
namespace WassersteinHarmonicMapUniqueness
open MathProofs.WassersteinLocalDomainReplacement
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean (d+1)
local notation "X" => (Fin d → ℝ)

set_option maxHeartbeats 2400000 in
theorem exists_smooth_inner_replacement_exhaustion
    (i : Fin (d+1)) (R : E ≃ₗᵢ[ℝ] E) (a : E)
    {Ω U : Set E} (oΩ : IsOpen Ω) (oU : IsOpen U)
    (bΩ : Bornology.IsBounded Ω) (conn : IsConnected Ω)
    (ch : HasRigidLipschitzBoundaryCharts Ω)
    {g : X → ℝ} {L : ℝ≥0} (gL : LipschitzWith L g)
    (hΩ : Ω ∩ U = sobRigidEpigraph i R a g ∩ U)
    {p : E} (pΩ : p ∈ Ω) (pU : p ∉ U)
    (x₀ : X) {ρ : ℝ} (hρ : 0 < ρ)
    (hgraph : ∀ x ∈ closedBall x₀ ρ, replacementChart i R a (x,g x) ∈ U) :
    ∃ (D : ℕ → Set E) (b : ℕ → X → ℝ) (L' : ℝ≥0) (e : ℕ → ℝ),
      (∀ n, IsOpen (D n) ∧ D n ⊆ Ω ∧ Bornology.IsBounded (D n) ∧
        IsConnected (D n) ∧ HasRigidLipschitzBoundaryCharts (D n) ∧ p ∈ D n) ∧
      Monotone D ∧
      (∀ x ∈ Ω, ∀ᶠ n in atTop, x ∈ D n) ∧
      Tendsto e atTop (𝓝 0) ∧
      (∀ n, ∀ y ∈ frontier (D n), ∃ x ∈ frontier Ω, dist y x ≤ e n) ∧
      (∀ n, ContDiff ℝ ∞ (b n) ∧ LipschitzWith L (b n)) ∧
      (∀ x, Tendsto (fun n => b n x) atTop (𝓝 (g x))) ∧
      (∀ n, ∃ c : X → ℝ, LipschitzWith L' c ∧
        D n ∩ U = sobRigidEpigraph i R a c ∩ U ∧
        (∀ x ∈ closedBall x₀ (ρ/2), c x = b n x)) := by
  let φ := replacementChart i R a
  let χ : ContDiffBump x₀ := ⟨ρ/2,ρ,half_pos hρ,half_lt_self hρ⟩
  obtain ⟨A,χlip⟩ := ContDiff.lipschitzWith_of_hasCompactSupport χ.hasCompactSupport
    (χ.contDiff (n := 1)) (by norm_num)
  obtain ⟨r,hr,K,hC,hKU,hKstrip⟩ := exists_closed_vertical_band_in_chart
    (oU.preimage φ.continuous) (isCompact_closedBall x₀ ρ) gL.continuous hgraph
  let s := r/6
  have hs : 0 < s := by dsimp [s]; positivity
  obtain ⟨_,b,hB,_,anti,hb⟩ := smooth_graph_monotone_brackets_finiteDimensional gL hs
  let ε (n : ℕ) := 3*(s*(1/4:ℝ)^n)
  have ε0 (n : ℕ) : 0 ≤ ε n := by dsimp [ε]; positivity
  have εb (n : ℕ) : ε n ≤ 3*s := by
    have hp : (1/4:ℝ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    dsimp [ε]
    nlinarith [mul_le_mul_of_nonneg_left hp hs.le]
  have εr (n : ℕ) : ε n < r := by
    have hh := εb n
    dsimp [s] at hh
    linarith
  have εt : Tendsto ε atTop (𝓝 0) := by
    have hh := (tendsto_const_nhds (x := 3*s)).mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/4:ℝ)) (by norm_num) (by norm_num))
    simpa [ε,mul_assoc] using hh
  let δ (n : ℕ) (x : X) := χ x*(b n x - g x)
  let c (n : ℕ) (x : X) := g x + δ n x
  have ce (n : ℕ) (x : X) : c n x = (1-χ x)*g x + χ x*b n x := by dsimp [c,δ]; ring
  have cb (n : ℕ) : LipschitzWith (L + A * (ε n).toNNReal) (c n) ∧
      ∀ x, g x ≤ c n x ∧ c n x ≤ g x+ε n := by
    have B := smooth_lip_inner_graph_local_blend_normed gL (hB n).2.2.2 χlip
      (fun x => ⟨χ.nonneg,χ.le_one⟩) (e := (ε n).toNNReal) (fun x => by
        rw [Real.coe_toNNReal _ (ε0 n)]
        have hh := hb n x
        exact ⟨by linarith [hh.2.2.1, pow_nonneg (by norm_num : 0 ≤ (1/4:ℝ)) n],
          hh.2.2.2⟩)
    have cc : c n = (fun x => (1-χ x)*g x + χ x*b n x) := funext (ce n)
    rw [cc]
    simpa only [Real.coe_toNNReal _ (ε0 n)] using B
  have δ0 (n : ℕ) (x : X) : 0 ≤ δ n x := by have hh := ((cb n).2 x).1; dsimp [c] at hh; linarith
  have δε (n : ℕ) (x : X) : δ n x ≤ ε n := by
    have hh := ((cb n).2 x).2
    dsimp [c] at hh
    linarith
  have δr (n : ℕ) (x : X) : δ n x < r := (δε n x).trans_lt (εr n)
  have hKs (n : ℕ) (z : X × ℝ) (hn : δ n z.1 ≠ 0) (hz : |z.2-g z.1| ≤ r) : z ∈ K := by
    apply hKstrip z _ hz
    rw [← χ.tsupport_eq]
    apply subset_tsupport
    intro hzero
    exact hn (by simp [δ,hzero])
  have δt (x : X) : Tendsto (fun n => δ n x) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds εt (fun n => δ0 n x) (fun n => δε n x)
  have δdec (n m : ℕ) (hm : n ≤ m) (x : X) : δ m x ≤ δ n x :=
    mul_le_mul_of_nonneg_left (sub_le_sub_right (anti hm x) _) χ.nonneg
  let D n := rigidPatchedDomain i R a Ω U K (c n)
  obtain ⟨C,_,hCφ,_⟩ := sobRigidChart_lip i R a
  have hCφ' : LipschitzWith C φ := hCφ
  have hfull (n : ℕ) := rigidPatchedDomain_complete i R a oΩ oU bΩ conn ch gL
    (cb n).1 hΩ hr (δ0 n) (δr n) (δε n) hC hKU (hKs n) hCφ'
  let L' := L + A * (3*s).toNNReal
  refine ⟨D,b,L',fun n => (C:ℝ)*ε n,?_,?_,?_,?_,?_,fun n => ⟨(hB n).2.1,(hB n).2.2.2⟩,?_,?_⟩
  · intro n
    have h := hfull n
    have hpK : φ.symm p ∉ K := fun hp => pU (by simpa using hKU hp)
    exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,Or.inl ⟨pΩ,hpK⟩⟩
  · intro n m hnm y hy
    change y ∈ rigidPatchedDomain i R a Ω U K (c n) at hy
    rcases hy with hy | ⟨hy,hu⟩
    · exact Or.inl hy
    · have he := δdec n m hnm (φ.symm y).1
      change c n (φ.symm y).1 < (φ.symm y).2 at hy
      refine Or.inr ⟨?_,hu⟩
      change c m (φ.symm y).1 < (φ.symm y).2
      dsimp [c] at hy ⊢
      linarith
  · intro x hx
    let z := φ.symm x
    have h0 : φ ⁻¹' Ω ∩ φ ⁻¹' U = strictEpi g ∩ φ ⁻¹' U := by
      have h := congrArg (fun Q : Set E => φ ⁻¹' Q) hΩ
      change φ ⁻¹' (Ω ∩ U) = φ ⁻¹' (sobRigidEpigraph i R a g ∩ U) at h
      rw [preimage_inter,preimage_inter] at h
      convert h using 1
      ext v
      change (v ∈ strictEpi g ∧ v ∈ φ ⁻¹' U) ↔ (φ.symm (φ v) ∈ strictEpi g ∧ v ∈ φ ⁻¹' U)
      rw [φ.symm_apply_apply]
    have ez := patch_pointwise_exhaustion hKU h0 δt (z := z) (by simpa [z] using hx)
    filter_upwards [ez] with n hn
    have epre := rigidPatchedDomain_preimage i R a Ω U K (c n)
    rw [← epre] at hn
    change φ (φ.symm x) ∈ D n at hn
    rwa [φ.apply_symm_apply] at hn
  · simpa using (tendsto_const_nhds (x := (C:ℝ))).mul εt
  · intro n
    exact (hfull n).2.2.2.2.2.2.2
  · intro x
    have h : Tendsto (fun n => b n x-g x) atTop (𝓝 0) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds εt
      · intro n
        have hh := (hb n x).2.2.1
        have H : 0 ≤ s*(1/4:ℝ)^n := by positivity
        linarith
      · intro n
        exact sub_le_iff_le_add.mpr (by simpa [add_comm,ε] using (hb n x).2.2.2)
    simpa only [sub_add_cancel,zero_add] using h.add (tendsto_const_nhds (x := g x))
  · intro n
    refine ⟨c n,(cb n).1.weaken ?_,(hfull n).2.2.2.2.2.1,?_⟩
    · dsimp [L']
      gcongr
      exact Real.toNNReal_mono (εb n)
    · intro x hx
      have χx : χ x = 1 := χ.one_of_mem_closedBall hx
      rw [ce,χx]
      ring

#print axioms exists_smooth_inner_replacement_exhaustion
end
end WassersteinHarmonicMapUniqueness
