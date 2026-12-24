import MathProofs.OrderValueHorizonExactReduction
import Mathlib.Analysis.Convex.Integral
namespace OrderValue
open MeasureTheory Filter Set Function Finset
noncomputable section
set_option maxHeartbeats 1500000

def panelPowerMoment {n:ℕ} (X:Law n) (p:ℝ):ℝ:=∑ i,X.p i*(X.x i)^p

theorem cell_power_moment_bound {Ω:Type*} [MeasurableSpace Ω]
    (P:Measure Ω) [IsProbabilityMeasure P] (Y:Ω→ℝ) (iy:Integrable Y P)
    (q:ℝ) (hq:0<q) (i2:Integrable (fun x=>Y x^(q+1)) P) (py:∀ x,0≤Y x) (s:Set Ω):
    let w:=(P s).toReal
    let m:=∫ x in s,Y x ∂P
    w*(m/w)^(q+1)≤∫ x in s,Y x^(q+1) ∂P:=by
  let w:=(P s).toReal
  let m:=∫ x in s,Y x ∂P
  change w*(m/w)^(q+1)≤_
  by_cases w0:w=0
  · rw [w0,zero_mul]
    exact integral_nonneg (fun x=>Real.rpow_nonneg (py x) _)
  have wP:0<w:=lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm w0)
  have ps:P s≠0:=by intro h;apply w0;unfold w;rw [h,ENNReal.toReal_zero]
  have C:Continuous (fun x:ℝ=>x^(q+1)):=Real.continuous_rpow_const (by linarith)
  have H:=(convexOn_rpow (p:=q+1) (by linarith)).map_set_average_le C.continuousOn isClosed_Ici
      ps (measure_ne_top P s) (Eventually.of_forall (fun x=>show Y x∈Ici (0:ℝ) from py x)) iy.integrableOn i2.integrableOn
  rw [setAverage_eq,setAverage_eq] at H
  simp only [smul_eq_mul] at H
  change (w⁻¹*m)^(q+1)≤w⁻¹*(∫ x in s,Y x^(q+1) ∂P) at H
  rw [←div_eq_inv_mul,←div_eq_inv_mul] at H
  simpa only [mul_comm] using (le_div_iff₀ wP).1 H

theorem partition_preserves_power_panel {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω → ℝ)
    (iy : Integrable Y P) (q:ℝ) (hq:0<q) (i2:Integrable (fun x=>Y x^(q+1)) P) (py : ∀ x, 0≤Y x)
    {n : ℕ} (s : Fin n → Set Ω) (hs : ∀ i, MeasurableSet (s i))
    (hd : Pairwise (Disjoint on s)) (cover : (⋃ i,s i)=Set.univ) :
    ∃ X : Law n, panelPowerMoment X (q+1)≤(∫ x,Y x^(q+1) ∂P) ∧ ∀ t : ℝ,
      (∀ i, (∀ x∈s i, t≤Y x) ∨ (∀ x∈s i, Y x≤t)) →
      stop X t=integralStage P Y t := by
  let w := fun i => (P (s i)).toReal
  let z := fun i => (∫ x in s i,Y x ∂P)/w i
  have mass : ∑ i,w i=1 := by
    unfold w
    rw [← ENNReal.toReal_sum (fun i _ => measure_ne_top P (s i)),← tsum_fintype]
    rw [← measure_iUnion hd hs,cover]
    simp
  let X : Law n := ⟨w,z,fun _ => ENNReal.toReal_nonneg,
    fun _ => div_nonneg (integral_nonneg py) ENNReal.toReal_nonneg,mass⟩
  have S : P = ∑ i,P.restrict (s i) := by
    have E := Measure.restrict_iUnion (μ:=P) hd hs
    rwa [cover,Measure.restrict_univ, Measure.sum_fintype] at E
  refine ⟨X,?_,?_⟩
  · change (∑ i,w i*(z i)^(q+1))≤_
    have H: (∑ i,∫ x in s i,Y x^(q+1) ∂P) = ∫ x,Y x^(q+1) ∂P := by
      conv_rhs => rw [S]
      symm
      exact integral_finset_sum_measure (fun i _ => i2.integrableOn)
    rw [←H]
    exact sum_le_sum (fun i _=>cell_power_moment_bound P Y iy q hq i2 py (s i))
  intro t cut
  change (∑ i, w i*max (z i) t) = ∫ x,max (Y x) t ∂P
  calc
    _ = ∑ i, ∫ x in s i,max (Y x) t ∂P :=
      Finset.sum_congr rfl (fun i _ => cell_mean_preserves_stop P Y iy (s i) (hs i) t (cut i))
    _ = _ := by
      conv_rhs => rw [S]
      symm
      exact integral_finset_sum_measure (fun i _ => (integrable_stage_max P iy t).integrableOn)


#print axioms cell_power_moment_bound
#print axioms partition_preserves_power_panel
end
end OrderValue
