import MathProofs.CorrelationGapBlockPrivateSimplexGeometry
import MathProofs.CorrelationGapBlockWeightedMomentDual
namespace MathProofs.FiniteMomentCompression
open Finset MathProofs.DiametralMixtures
noncomputable section
set_option maxHeartbeats 600000
variable {α ι:Type*} [Fintype α] [Fintype ι] [DecidableEq α] [DecidableEq ι]

def mixtureDiff (V:ι→α→ℝ)(a b:ι→ℝ)(x:α):ℝ:=mix V a x-mix V b x

/-- An exact private-coordinate representation transports coefficient
L1 to a weighted ambient L1 with the common scale T. -/
theorem weighted_readout_scale (V:ι→α→ℝ)(pivot:ι→α)(inj:Function.Injective pivot)
    (W:ι→ℝ)(T:ℝ)(Tp:0<T)(Wp:∀i,0<W i)
    (c:α→ℝ)(cp:∀i,c (pivot i)=W i)(coff:∀x,x∉univ.image pivot→ c x=0)
    (special:∀i j,V i (pivot j)=if i=j then T/W j else 0)(a b:ι→ℝ):
    (∑x,c x*|mixtureDiff V a b x|)=T*(∑i,|a i-b i|):=by
  let U:=univ.image pivot
  have E:(∑x∈U,c x*|mixtureDiff V a b x|)=∑x,c x*|mixtureDiff V a b x|:=by
    apply sum_subset (subset_univ U)
    intro x _ h;simp [coff x h]
  rw [←E]
  unfold U
  rw [sum_image (fun _ _ _ _ h=>inj h),mul_sum]
  apply sum_congr rfl
  intro i _
  rw [cp]
  have G:W i*mixtureDiff V a b (pivot i)=T*(a i-b i):=by
    unfold mixtureDiff
    rw [private_coordinate_readout V pivot W T special a i,
      private_coordinate_readout V pivot W T special b i]
    field_simp [(Wp i).ne'] <;> ring
  have H:=congrArg abs G
  simpa only [abs_mul,abs_of_nonneg (Wp i).le,abs_of_nonneg Tp.le] using H

theorem inverse_metric_core (V:ι→α→ℝ)(a b:ι→ℝ)(c:α→ℝ)(T K:ℝ)(Kp:0<K)
    (readout:(∑x,c x*|mixtureDiff V a b x|)=T*(∑i,|a i-b i|))
    (bound:(∑x,c x*|mixtureDiff V a b x|)  ≤  K*(∑x,|mixtureDiff V a b x|)):
    T/K*tv a b  ≤  tv (mix V a) (mix V b):=by
  rw [readout] at bound
  unfold tv
  change T/K*((∑i,|a i-b i|)/2)  ≤  (∑x,|mixtureDiff V a b x|)/2
  apply (le_div_iff₀ (by norm_num:0<(2:ℝ))).mpr
  rw [show T/K*((∑i,|a i-b i|)/2)*2=T*(∑i,|a i-b i|)/K by ring]
  exact (div_le_iff₀ Kp).mpr (by simpa [mul_comm] using bound)

theorem inverse_metric_eq_core (V:ι→α→ℝ)(a b:ι→ℝ)(c:α→ℝ)(T K:ℝ)(Kp:0<K)
    (readout:(∑x,c x*|mixtureDiff V a b x|)=T*(∑i,|a i-b i|)):
    T/K*tv a b=tv (mix V a) (mix V b) ↔
    (∑x,c x*|mixtureDiff V a b x|)=K*(∑x,|mixtureDiff V a b x|):=by
  rw [readout]
  unfold tv
  change T/K*((∑i,|a i-b i|)/2)=(∑x,|mixtureDiff V a b x|)/2 ↔ _
  constructor
  · intro H
    field_simp [Kp.ne'] at H
    nlinarith
  · intro H
    field_simp [Kp.ne']
    nlinarith

#print axioms weighted_readout_scale
#print axioms inverse_metric_core
#print axioms inverse_metric_eq_core
end
end MathProofs.FiniteMomentCompression
