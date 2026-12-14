import Mathlib.Topology.Semicontinuous
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! Discrete EVI from convexity on common-base generalized geodesics.
This is the abstract resolvent step, not a construction of those
geodesics for the confined power entropy. -/
open Set Filter
open scoped Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {Y : Type*} [MetricSpace Y]

def HasCommonBaseSquaredConvexity (E : Y → ℝ) : Prop :=
  ∀ a x y : Y, ∀ θ ∈ Icc (0:ℝ) 1, ∃ z : Y,
    E z ≤ (1-θ)*E x+θ*E y ∧
    dist a z ^ 2 ≤ (1-θ)*dist a x ^ 2+θ*dist a y ^ 2-θ*(1-θ)*dist x y ^ 2

def IsEntropyResolvent (E : Y → ℝ) (h : ℝ) (a x : Y) : Prop :=
  ∀ z : Y, E x + dist a x ^ 2/(2*h) ≤ E z + dist a z ^ 2/(2*h)

theorem compact_lsc_exists_min {F : Y → ℝ} [CompactSpace Y] [Nonempty Y]
    (lsc : LowerSemicontinuous F) (b : BddBelow (range F)) :
    ∃ x : Y, ∀ y : Y, F x ≤ F y := by
  let m := sInf (range F)
  let A (n : ℕ) := F ⁻¹' Iic (m+1/((n:ℝ)+1))
  have closed (n : ℕ) : IsClosed (A n) := lsc.isClosed_preimage _
  have ant : Antitone A := by
    intro i j hij x hx
    have h : (i:ℝ) ≤ j := by exact_mod_cast hij
    have ht : (1:ℝ)/((j:ℝ)+1) ≤ 1/((i:ℝ)+1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    exact (show F x ≤ m+1/((j:ℝ)+1) from hx).trans (add_le_add_left ht _)
  have ne (n : ℕ) : (A n).Nonempty := by
    have h : m < m+1/((n:ℝ)+1) := lt_add_of_pos_right _ (by positivity)
    obtain ⟨_,⟨y,rfl⟩,hy⟩ := exists_lt_of_csInf_lt (range_nonempty F) h
    exact ⟨y,hy.le⟩
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed A (fun n ↦ ant (Nat.le_succ n)) ne
    (closed 0).isCompact closed
  have he (n : ℕ) : F x ≤ m+1/((n:ℝ)+1) := mem_iInter.mp hx n
  have hL : Tendsto (fun n : ℕ ↦ (1:ℝ)/((n:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_add (tendsto_const_nhds (x:=(1:ℝ))))
  have ht := ge_of_tendsto' (tendsto_const_nhds.add hL) he
  rw [add_zero] at ht
  exact ⟨x,fun y ↦ ht.trans (csInf_le b (mem_range_self y))⟩

theorem compact_entropy_resolvent_exists [CompactSpace Y]
    {E : Y → ℝ} (lsc : LowerSemicontinuous E) (b : BddBelow (range E))
    {h : ℝ} (hp : 0 < h) (a : Y) :
    ∃ x, IsEntropyResolvent E h a x := by
  letI : Nonempty Y := ⟨a⟩
  have c : Continuous (fun z : Y ↦ dist a z ^ 2/(2*h)) := by fun_prop
  obtain ⟨m,hm⟩ := b
  refine compact_lsc_exists_min (lsc.add c.lowerSemicontinuous) ⟨m,?_⟩
  rintro _ ⟨z,rfl⟩
  exact (hm (mem_range_self (f:=E) z)).trans (le_add_of_nonneg_right (by positivity))

theorem entropy_resolvent_discrete_evi {E : Y → ℝ} (gc : HasCommonBaseSquaredConvexity E)
    {h : ℝ} (hp : 0 < h) {a x : Y} (res : IsEntropyResolvent E h a x) (y : Y) :
    dist x y ^ 2 + 2*h*E x + dist a x ^ 2 ≤ dist a y ^ 2 + 2*h*E y := by
  have t : ∀ θ ∈ Ioo (0:ℝ) 1,
      (1-θ)*dist x y ^ 2 + 2*h*E x + dist a x ^ 2 ≤ dist a y ^ 2 + 2*h*E y := by
    intro θ hθ
    obtain ⟨z,hz,dz⟩ := gc a x y θ ⟨hθ.1.le,hθ.2.le⟩
    have pre : 2*h*(E x + dist a x ^ 2/(2*h)) ≤ 2*h*(E z + dist a z ^ 2/(2*h)) :=
      mul_le_mul_of_nonneg_left (res z) (by positivity)
    have hex : ∀ v : Y, 2*h*(E v + dist a v ^ 2/(2*h)) = 2*h*E v+dist a v ^ 2 := by
      intro v
      field_simp [hp.ne']; ring
    rw [hex x,hex z] at pre
    have comp := pre.trans (add_le_add (mul_le_mul_of_nonneg_left hz (by positivity)) dz)
    have scaled : θ*((1-θ)*dist x y ^ 2 + 2*h*E x + dist a x ^ 2) ≤
        θ*(dist a y ^ 2 + 2*h*E y) := by linarith only [comp]
    exact le_of_mul_le_mul_left scaled hθ.1
  have L : Tendsto (fun θ : ℝ ↦ (1-θ)*dist x y ^ 2 + 2*h*E x + dist a x ^ 2)
        (𝓝[>] 0) (𝓝 ((1-0)*dist x y ^ 2 + 2*h*E x + dist a x ^ 2)) := by
    have c : Continuous (fun θ : ℝ ↦ (1-θ)*dist x y ^ 2 + 2*h*E x + dist a x ^ 2) := by fun_prop
    exact c.continuousAt.continuousWithinAt
  simpa only [sub_zero,one_mul] using
    le_of_tendsto L (by filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with θ hθ; exact t θ hθ)

theorem entropy_resolvent_unique {E : Y → ℝ} (gc : HasCommonBaseSquaredConvexity E)
    {h : ℝ} (hp : 0 < h) {a x y : Y}
    (rx : IsEntropyResolvent E h a x) (ry : IsEntropyResolvent E h a y) : x = y := by
  have hx := entropy_resolvent_discrete_evi gc hp rx y
  have hy := entropy_resolvent_discrete_evi gc hp ry x
  rw [dist_comm y x] at hy
  apply dist_eq_zero.mp
  nlinarith only [hx,hy,sq_nonneg (dist x y)]

theorem entropy_resolvent_cross_step {E : Y → ℝ} (gc : HasCommonBaseSquaredConvexity E)
    {h k : ℝ} (hp : 0 < h) (kp : 0 < k) {a x b y : Y}
    (rx : IsEntropyResolvent E h a x) (ry : IsEntropyResolvent E k b y) :
    (h+k)*dist x y ^ 2 ≤ k*dist a y ^ 2 + h*dist x b ^ 2 := by
  have hx := mul_le_mul_of_nonneg_left (entropy_resolvent_discrete_evi gc hp rx y) kp.le
  have hy := mul_le_mul_of_nonneg_left (entropy_resolvent_discrete_evi gc kp ry x) hp.le
  rw [dist_comm y x,dist_comm b x] at hy
  nlinarith only [hx,hy,mul_nonneg kp.le (sq_nonneg (dist a x)),mul_nonneg hp.le (sq_nonneg (dist b y))]

#print axioms compact_lsc_exists_min
#print axioms compact_entropy_resolvent_exists
#print axioms entropy_resolvent_discrete_evi
#print axioms entropy_resolvent_unique
#print axioms entropy_resolvent_cross_step
end
end WassersteinHarmonicMapUniqueness
