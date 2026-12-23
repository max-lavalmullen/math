import MathProofs.WassersteinLocalizedHarnackChain
import MathProofs.WassersteinNearestBoundaryDepth
import MathProofs.WassersteinInteriorCorkscrew

/-! Dyadic corkscrew chains convert bounded one-scale Harnack
comparisons into a positive-power bound in the inverse boundary depth.
The harmonic function is required only on an enlarged cap. -/
open Set Filter Metric MeasureTheory
open scoped Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean (d+1)

theorem first_dyadic_overshoot {s δ : ℝ} (δ0 : 0 < δ) (δs : δ ≤ s) :
    ∃ k : ℕ, s ≤ (2:ℝ)^k*δ ∧ (2:ℝ)^k*δ < 2*s := by
  have ex : ∃ k : ℕ, s ≤ (2:ℝ)^k*δ := by
    obtain ⟨k,kbig⟩ := pow_unbounded_of_one_lt (s/δ) (by norm_num : (1:ℝ)<2)
    exact ⟨k,((div_lt_iff₀ δ0).mp kbig).le⟩
  let k := Nat.find ex
  have hk : s ≤ (2:ℝ)^k*δ := Nat.find_spec ex
  refine ⟨k,hk,?_⟩
  by_cases kz : k = 0
  · rw [kz,pow_zero,one_mul]
    linarith
  · obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero kz
    have notbig := Nat.find_min ex (show m < Nat.find ex by change m < k; omega)
    have B : (2:ℝ)^m*δ < s := lt_of_not_ge notbig
    rw [hm,pow_succ]
    linarith

theorem pow_bound_by_depth_ratio {K δ s : ℝ} (K2 : 2 ≤ K) (δ0 : 0 < δ) (_s0 : 0 < s)
    {k : ℕ} (hk : (2:ℝ)^k*δ < 2*s) :
    K^k ≤ (2*s/δ)^(Real.log K/Real.log 2) := by
  let β := Real.log K/Real.log 2
  have K0 : 0 < K := (by norm_num : (0:ℝ)<2).trans_le K2
  have β0 : 0 ≤ β := div_nonneg (Real.log_nonneg (by linarith)) (Real.log_nonneg (by norm_num))
  have Q : (2:ℝ)^β = K := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    have h : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1:ℝ)<2)).ne'
    have eq : Real.log 2*β = Real.log K := by dsimp [β]; field_simp
    rw [eq,Real.exp_log K0]
  have E0 : ((2:ℝ)^k)^β = K^k := by
    rw [← Real.rpow_natCast (2:ℝ) k,← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),
      mul_comm (k:ℝ) β,Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),Q,Real.rpow_natCast]
  rw [← E0]
  exact Real.rpow_le_rpow (pow_nonneg (by norm_num) _) ((lt_div_iff₀ δ0).mpr hk).le β0

set_option maxHeartbeats 2200000 in
theorem bounded_rigid_dyadic_depth_harnack {Ω : Set E} (oΩ : IsOpen Ω)
    (bΩ : Bornology.IsBounded Ω) (ne : Ωᶜ.Nonempty)
    (ch : HasRigidLipschitzBoundaryCharts Ω) :
    ∃ C > (0:ℝ), ∃ β > (0:ℝ), ∃ A > 1, ∃ r₀ > (0:ℝ),
      ∀ y ∈ frontier Ω, ∀ r ∈ Ioo 0 r₀,
      ∃ p ∈ Ω, dist p y ≤ r/8 ∧
      ∀ {u : E → ℝ}, HasInteriorRadialMean (Ω ∩ ball y (A*r)) u →
        Integrable u volume → (∀ z, 0 ≤ u z) →
      ∀ x ∈ Ω, dist x y ≤ r →
        u x ≤ (C*(2*r/infDist x Ωᶜ)^β)*u p := by
  classical
  obtain ⟨θ,θ0,R,R0,corks⟩ := bounded_rigid_uniform_interior_corkscrew oΩ bΩ ch
  let η := min 1 (θ/4)
  have η0 : 0 < η := lt_min zero_lt_one (by positivity)
  have η1 : η ≤ 1 := min_le_left _ _
  have ηθ : η ≤ θ/4 := min_le_right _ _
  obtain ⟨N,N0,A,A1,S,S0,compare⟩ := bounded_rigid_localized_harnack_step oΩ bΩ ch η0
  let K := max 2 N
  let β := Real.log K/Real.log 2
  let T := 4*A+3
  have K2 : 2 ≤ K := le_max_left _ _
  have K0 : 0 < K := (by norm_num : (0:ℝ)<2).trans_le K2
  have β0 : 0 < β := div_pos (Real.log_pos (by linarith)) (Real.log_pos (by norm_num))
  have A0 : 0 < A := zero_lt_one.trans A1
  refine ⟨K^2,by positivity,β,β0,T,by dsimp [T]; linarith,
    min R S/4,div_pos (lt_min R0 S0) (by norm_num),?_⟩
  intro y hy r hr
  have rR : 4*r < R := by
    have b := hr.2.trans_le (div_le_div_of_nonneg_right (min_le_left R S) (by norm_num : (0:ℝ)≤4))
    linarith
  have rS : 4*r < S := by
    have b := hr.2.trans_le (div_le_div_of_nonneg_right (min_le_right R S) (by norm_num : (0:ℝ)≤4))
    linarith
  obtain ⟨p,hp,py,pd⟩ := interiorCorkscrew_depth ne θ0 (corks y hy)
    ⟨hr.1,by linarith [hr.1]⟩
  refine ⟨p,hp,py,?_⟩
  intro u mean iu nu x hx xy
  obtain ⟨b,hb,δ0,eqδ⟩ := euclidean_interior_nearest_boundary_depth oΩ ne hx
  let δ := infDist x Ωᶜ
  have yOut : y ∈ Ωᶜ := (oΩ.frontier_eq.le hy).2
  have δr : δ ≤ r := (infDist_le_dist_of_mem (x:=x) yOut).trans xy
  have by2 : dist b y ≤ 2*r := by
    linarith [dist_triangle b x y,dist_comm b x]
  obtain ⟨k,kr,k2r⟩ := first_dyadic_overshoot δ0 δr
  let s (j : ℕ) := (2:ℝ)^j*δ
  have s0 (j : ℕ) : 0 < s j := mul_pos (by positivity) δ0
  have sk (j : ℕ) (jle : j ≤ k) : s j < 2*r :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) jle) δ0.le).trans_lt k2r
  have pt (j : ℕ) (jle : j ≤ k) :
      ∃ c ∈ Ω, dist c b ≤ s j/8 ∧ θ*s j ≤ infDist c Ωᶜ :=
    interiorCorkscrew_depth ne θ0 (corks b hb) ⟨s0 j,by linarith [sk j jle,hr.1]⟩
  let c (j : ℕ) : E := if jle : j ≤ k then Classical.choose (pt j jle) else x
  have cc (j : ℕ) (jle : j ≤ k) : c j ∈ Ω ∧ dist (c j) b ≤ s j/8 ∧ θ*s j ≤ infDist (c j) Ωᶜ := by
    simpa only [c,dif_pos jle] using Classical.choose_spec (pt j jle)
  have doCompare {w : E} (hw : w ∈ frontier Ω) {a : ℝ} (ha : a ∈ Ioo 0 S)
      {z z' : E} (hz : z ∈ Ω) (hz' : z' ∈ Ω) (zz : dist z w ≤ a) (zz' : dist z' w ≤ a)
      (dz : η*a ≤ infDist z Ωᶜ) (dz' : η*a ≤ infDist z' Ωᶜ)
      (hA : dist w y+A*a ≤ T*r) :
      u z ≤ K*u z' := by
    have M : HasInteriorRadialMean (Ω ∩ ball w (A*a)) u := by
      have ss : Ω ∩ ball w (A*a) ⊆ Ω ∩ ball y (T*r) := by
        intro v hv
        refine ⟨hv.1,?_⟩
        have h : dist v w < A*a := hv.2
        exact show dist v y < T*r by linarith [dist_triangle v w y]
      intro z hz t v ht tv incl
      exact mean z (ss hz) t v ht tv (incl.trans ss)
    exact (compare w hw a ha z hz z' hz' zz zz' dz dz' M iu nu).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (nu z'))
  have ca (j : ℕ) (jle : j ≤ k) : dist b y+A*s j ≤ T*r := by
    have e := mul_le_mul_of_nonneg_left (sk j jle).le A0.le
    dsimp [T]
    nlinarith [mul_nonneg A0.le hr.1.le]
  have init : u x ≤ K*u (c 0) := by
    obtain ⟨o,n,d⟩ := cc 0 (Nat.zero_le k)
    have es : s 0 = δ := by simp [s]
    rw [es] at n d
    apply doCompare hb ⟨δ0,by linarith [hr.1]⟩ hx o eqδ.le (by linarith)
      (by simpa [δ] using mul_le_mul_of_nonneg_right η1 δ0.le) _ _
    · exact (mul_le_mul_of_nonneg_right (ηθ.trans (by linarith)) δ0.le).trans d
    · simpa only [es] using ca 0 (Nat.zero_le k)
  have next (j : ℕ) (jlt : j < k) : u (c j) ≤ K*u (c (j+1)) := by
    obtain ⟨o,n,d⟩ := cc j jlt.le
    obtain ⟨o',n',d'⟩ := cc (j+1) jlt
    have ss : s (j+1) = 2*s j := by dsimp [s]; rw [pow_succ]; ring
    apply doCompare hb ⟨s0 _,by linarith [sk (j+1) jlt,hr.1]⟩ o o' (by linarith [s0 j])
      (by linarith [s0 (j+1)]) _ _ (ca (j+1) jlt)
    · rw [ss,← mul_assoc]
      exact (mul_le_mul_of_nonneg_right (by linarith) (s0 j).le).trans d
    · exact (mul_le_mul_of_nonneg_right (ηθ.trans (by linarith)) (s0 (j+1)).le).trans d'
  have mid : u (c 0) ≤ K^k*u (c k) := harnack_iterate_discrete K0.le (fun j ↦ u (c j)) next
  obtain ⟨ok,nk,dk⟩ := cc k le_rfl
  have fin : u (c k) ≤ K*u p := by
    have dx : dist (c k) y ≤ 4*r := by
      linarith [dist_triangle (c k) b y,sk k le_rfl]
    have dp : dist p y ≤ 4*r := by linarith [hr.1]
    have ee : η*(4*r) ≤ θ*r := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (show η*4 ≤ θ by linarith) hr.1.le
    have dc1 : η*(4*r) ≤ infDist (c k) Ωᶜ :=
      ee.trans ((mul_le_mul_of_nonneg_left (show r ≤ s k from kr) θ0.le).trans dk)
    have dP : η*(4*r) ≤ infDist p Ωᶜ := ee.trans pd
    have loc : dist y y + A*(4*r) ≤ T*r := by
      rw [dist_self,zero_add]
      dsimp [T]
      nlinarith [hr.1]
    exact doCompare hy (a:=4*r) ⟨by linarith [hr.1],rS⟩ ok hp dx dp dc1 dP loc

  calc
    _ ≤ K*u (c 0) := init
    _ ≤ K*(K^k*u (c k)) := mul_le_mul_of_nonneg_left mid K0.le
    _ ≤ K*(K^k*(K*u p)) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left fin (pow_nonneg K0.le _)) K0.le
    _ = (K^2*K^k)*u p := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_bound_by_depth_ratio K2 δ0 hr.1 k2r) (sq_nonneg K)) (nu p)

#print axioms bounded_rigid_dyadic_depth_harnack
end
end WassersteinHarmonicMapUniqueness
