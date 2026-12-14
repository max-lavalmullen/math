import MathProofs.WassersteinQuadraticCyclic
import MathProofs.WassersteinLinearCyclic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Covering.Besicovitch

/-! The scaled transport graph at a density point can approximate any
finite tuple of its derivative graph using a common dilation. Therefore
the derivative, not only the original graph, is cyclically monotone. -/
open MeasureTheory MeasureTheory.Measure Set Filter Asymptotics Metric
open scoped ENNReal NNReal Topology InnerProductSpace Pointwise BigOperators
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {m : Measure E} [IsAddHaarMeasure m]

theorem chart_tangent_tuple_close {ι : Type*} [Fintype ι] {S : Set E} {T : E → E}
    {x : E} {D : E →L[ℝ] E}
    (density : Tendsto (fun r : ℝ ↦ m (S ∩ closedBall x r) / m (closedBall x r))
      (𝓝[>] 0) (𝓝 1)) (der : HasFDerivWithinAt T D S x)
    (v : ι → E) {ε : ℝ} (ep : 0 < ε) :
    ∃ (r : ℝ) (u : ι → E), 0 < r ∧ ∀ i, x+r • u i ∈ S ∧
      ‖u i-v i‖ < ε ∧ ‖r⁻¹ • (T (x+r • u i)-T x)-D (v i)‖ < ε := by
  classical
  let M := 1+‖D‖+∑ i, ‖v i‖
  have nonn : 0 ≤ ∑ i, ‖v i‖ := Finset.sum_nonneg (fun i _ ↦ norm_nonneg (v i))
  have M1 : 1 ≤ M := by dsimp [M]; linarith [norm_nonneg D]
  let δ := min 1 (ε/(2*M))
  have dp : 0 < δ := lt_min zero_lt_one (div_pos ep (by linarith))
  have d1 : δ ≤ 1 := min_le_left _ _
  have dε : δ * M ≤ ε/2 := by
    calc
      _ ≤ (ε/(2*M))*M := mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)
      _ = ε/2 := by field_simp; ring
  have near := der.isLittleO.bound dp
  obtain ⟨R,Rp,Rbound⟩ := mem_nhdsWithin_iff.1 near
  have N (i : ι) : ∀ᶠ r in 𝓝[>] (0:ℝ),
      (S ∩ ({x} + r • closedBall (v i) δ)).Nonempty :=
    eventually_nonempty_inter_smul_of_density_one m S x density _
      measurableSet_closedBall (measure_closedBall_pos m _ dp).ne'
  have H (i : ι) : ∀ᶠ r in 𝓝[>] (0:ℝ), {x} + r • closedBall (v i) δ ⊆ ball x R :=
    nhdsWithin_le_nhds (eventually_singleton_add_smul_subset isBounded_closedBall (ball_mem_nhds x Rp))
  obtain ⟨r,hN,hH,rp⟩ := ((Filter.eventually_all.2 N).and
    ((Filter.eventually_all.2 H).and self_mem_nhdsWithin)).exists
  have rp' : 0 < r := rp
  have choose (i : ι) : ∃ u ∈ closedBall (v i) δ, x+r • u ∈ S ∩ ball x R := by
    obtain ⟨y,hy,ys⟩ := hN i
    obtain ⟨a,ha,eq⟩ : ∃ a ∈ closedBall (v i) δ, y = x+r • a := by
      simp only [singleton_add,mem_image,mem_smul_set] at ys
      obtain ⟨w,⟨a,ha,rfl⟩,h⟩ := ys
      exact ⟨a,ha,h.symm⟩
    refine ⟨a,ha,?_⟩
    rw [← eq]
    exact ⟨hy,hH i ys⟩
  choose u hu hU using choose
  refine ⟨r,u,rp',?_⟩
  intro i
  have dist : ‖u i-v i‖ ≤ δ := by simpa only [mem_closedBall,dist_eq_norm] using hu i
  have vsum : ‖v i‖ ≤ ∑ j, ‖v j‖ :=
    Finset.single_le_sum (f:=fun j ↦ ‖v j‖) (fun j _ ↦ norm_nonneg _) (Finset.mem_univ i)
  have uBd : ‖u i‖ ≤ ‖v i‖+δ := by
    simpa only [sub_add_cancel,add_comm δ] using
      (norm_add_le (u i-v i) (v i)).trans (add_le_add_right dist _)
  have R := Rbound ⟨(hU i).2,(hU i).1⟩
  change ‖T (x+r • u i)-T x-D (x+r • u i-x)‖ ≤ δ*‖x+r • u i-x‖ at R
  rw [show x+r • u i-x = r • u i by abel,map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos rp'] at R
  have sub : r⁻¹ • (T (x+r • u i)-T x)-D (u i) =
      r⁻¹ • (T (x+r • u i)-T x-r • D (u i)) := by
    simp only [smul_sub,smul_smul,inv_mul_cancel₀ rp'.ne',one_smul]
  have est : ‖r⁻¹ • (T (x+r • u i)-T x)-D (u i)‖ ≤ δ*‖u i‖ := by
    rw [sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr rp'.le)]
    calc
      _ ≤ r⁻¹ * (δ*(r*‖u i‖)) := mul_le_mul_of_nonneg_left R (inv_nonneg.mpr rp'.le)
      _ = _ := by field_simp; ring
  have w : ‖r⁻¹ • (T (x+r • u i)-T x)-D (v i)‖ ≤ δ*M := by
    let p := r⁻¹ • (T (x+r • u i)-T x)
    calc
      _ = ‖(p-D (u i))+D (u i-v i)‖ := by rw [map_sub]; congr 1; abel
      _ ≤ ‖p-D (u i)‖+‖D (u i-v i)‖ := norm_add_le _ _
      _ ≤ δ*‖u i‖+‖D‖*δ := add_le_add est
        ((D.le_opNorm _).trans (mul_le_mul_of_nonneg_left dist (norm_nonneg _)))
      _ ≤ δ*M := by
        dsimp [M]
        nlinarith [mul_le_mul_of_nonneg_left (show ‖u i‖ ≤ 1+∑ j, ‖v j‖ by linarith) dp.le]
  have dε' : δ < ε := by
    have H : δ ≤ δ*M := by simpa using mul_le_mul_of_nonneg_left M1 dp.le
    linarith
  exact ⟨(hU i).1,dist.trans_lt dε',w.trans_lt (by linarith)⟩

theorem cyclic_graph_tangent {S : Set E} {T : E → E} {x : E} {D : E →L[ℝ] E}
    (density : Tendsto (fun r : ℝ ↦ m (S ∩ closedBall x r) / m (closedBall x r))
      (𝓝[>] 0) (𝓝 1)) (der : HasFDerivWithinAt T D S x)
    (cyc : CyclicMonotoneCouplingSet ((fun y ↦ (y,T y)) '' S)) :
    CyclicMonotoneCouplingSet (Set.range (fun y ↦ (y,D y))) := by
  suffices H : ∀ (n : ℕ) (v : Fin (n+1) → E),
      (∑ i, ⟪v (finRotate (n+1) i)-v i,D (v i)⟫_ℝ) ≤ 0 by
    intro p hp L hL
    let V := @Fin.cons _ (fun _ ↦ E × E) p L.get
    have vG (i : Fin (L.length+1)) : V i ∈ Set.range (fun y ↦ (y,D y)) := by
      refine Fin.cases hp (fun j ↦ ?_) i
      exact hL _ (List.get_mem _ _)
    have y (i) : D (V i).1 = (V i).2 := by obtain ⟨w,e⟩ := vG i; rw [← e]
    have P := cyclicPathScore_sum_rotate V
    simp only [V,Fin.cons_zero,Fin.cons_succ,List.ofFn_get] at P
    rw [P]
    have B := H L.length (fun i ↦ (V i).1)
    simp only [y] at B
    exact B
  intro n v
  let R := finRotate (n+1)
  let A (w : Fin (n+1) → E × E) : ℝ := ∑ i, ⟪(w (R i)).1-(w i).1,(w i).2⟫_ℝ
  let Q := {w | A w ≤ 0}
  have cA : Continuous A := continuous_finset_sum _ (fun i _ ↦
    (((continuous_apply (R i)).fst).sub ((continuous_apply i).fst)).inner ((continuous_apply i).snd))
  have cQ : IsClosed Q := isClosed_le cA continuous_const
  have mem : (fun i ↦ (v i,D (v i))) ∈ closure Q := by
    apply Metric.mem_closure_iff.mpr
    intro ε ep
    obtain ⟨r,u,rp,U⟩ := chart_tangent_tuple_close density der v ep
    let w (i : Fin (n+1)) := (u i,r⁻¹ • (T (x+r • u i)-T x))
    let P (i : Fin (n+1)) := (x+r • u i,T (x+r • u i))
    have GP (i) : P i ∈ (fun y ↦ (y,T y)) '' S := mem_image_of_mem _ (U i).1
    have B := cyc (P 0) (GP 0) (List.ofFn (fun i : Fin n ↦ P i.succ))
      (by intro q hq; obtain ⟨i,rfl⟩ := (List.mem_ofFn' _ _).mp hq; exact GP _)
    rw [cyclicPathScore_sum_rotate] at B
    have eu (i : Fin (n+1)) : (P (R i)).1-(P i).1 = r • (u (R i)-u i) := by
      dsimp [P]; rw [smul_sub]; abel
    have ew (i : Fin (n+1)) : (P i).2 = r • (w i).2 + T x := by
      dsimp [P,w]; rw [smul_smul,mul_inv_cancel₀ rp.ne',one_smul,sub_add_cancel]
    have elem (i : Fin (n+1)) :
        ⟪(P (R i)).1-(P i).1,(P i).2⟫_ℝ =
          r^2*⟪u (R i)-u i,(w i).2⟫_ℝ+r*(⟪u (R i),T x⟫_ℝ-⟪u i,T x⟫_ℝ) := by
      rw [eu,ew,real_inner_smul_left,inner_add_right,real_inner_smul_right]
      simp only [inner_sub_left]
      ring
    change (∑ i, ⟪(P (R i)).1-(P i).1,(P i).2⟫_ℝ) ≤ 0 at B
    simp only [elem,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_sub_distrib] at B
    rw [Equiv.sum_comp R (fun i ↦ ⟪u i,T x⟫_ℝ),_root_.sub_self,mul_zero,add_zero] at B
    have H : w ∈ Q := by
      change A w ≤ 0
      exact nonpos_of_mul_nonpos_right B (pow_pos rp 2)
    refine ⟨w,H,(dist_pi_lt_iff ep).2 ?_⟩
    intro i
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨by rw [dist_comm,dist_eq_norm]; exact (U i).2.1,
      by rw [dist_comm,dist_eq_norm]; exact (U i).2.2⟩
  exact cQ.closure_subset_iff.mpr Subset.rfl mem

#print axioms chart_tangent_tuple_close
#print axioms cyclic_graph_tangent
end
end WassersteinHarmonicMapUniqueness
