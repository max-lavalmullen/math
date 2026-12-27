import MathProofs.CorrelationGapBlockPrivateSimplex
namespace MathProofs.FiniteMomentCompression
open Finset MathProofs.DiametralMixtures
noncomputable section
variable {α ι:Type*} [Fintype α] [Fintype ι] [DecidableEq α] [DecidableEq ι]

/-- Every barycentric coordinate of a private-coordinate simplex can be read
from a single ambient mass. In particular its mixture map is injective
on the entire coefficient space, not just on nonnegative weights. -/
theorem private_coordinate_readout (V:ι→α→ℝ)(pivot:ι→α)(W:ι→ℝ)(T:ℝ)
    (special:∀i j,V i (pivot j)=if i=j then T/W j else 0)(a:ι→ℝ)(j:ι):
    mix V a (pivot j)=a j*T/W j:=by
  unfold mix
  rw [sum_eq_single j]
  · rw [special j j,if_pos rfl];ring
  · intro i _ ne
    rw [special i j,if_neg ne,mul_zero]
  · simp

theorem private_mixture_injective (V:ι→α→ℝ)(pivot:ι→α)(W:ι→ℝ)(T:ℝ)
    (pos:0<T)(wp:∀j,0<W j)(special:∀i j,V i (pivot j)=if i=j then T/W j else 0):
    Function.Injective (mix V):=by
  intro a b E
  funext j
  have H:=congrFun E (pivot j)
  rw [private_coordinate_readout V pivot W T special a j,
    private_coordinate_readout V pivot W T special b j] at H
  have K:a j*T=b j*T:=by
    calc
      _=(a j*T/W j)*W j:=by field_simp [(wp j).ne']
      _=(b j*T/W j)*W j:=by rw [H]
      _=_:=by field_simp [(wp j).ne']
  exact (mul_right_cancel₀ pos.ne') K

/-- The mixture map sends every probability weight vector to a nonnegative,
supported vector with the prescribed moments. -/
theorem private_mixture_feasible {k:ℕ}(φ:α→Fin k→ℝ)(m:Fin k→ℝ)
    (S:Finset α)(V:ι→α→ℝ)(vn:∀i x,0 ≤ V i x)
    (v0:∀i x,x∉S→V i x=0)(vm:∀i j,∑x,V i x*φ x j=m j)
    (a:ι→ℝ)(an:∀i,0 ≤ a i)(asum:∑i,a i=1):
    (∀x,0 ≤ mix V a x)∧(∀x,x∉S→mix V a x=0)∧
      (∀j,∑x,mix V a x*φ x j=m j):=by
  refine ⟨?_,?_,?_⟩
  · intro x
    unfold mix
    exact sum_nonneg (fun i _=>mul_nonneg (an i) (vn i x))
  · intro x hx
    unfold mix
    simp [v0 _ x hx]
  · intro j
    unfold mix
    simp_rw [sum_mul]
    rw [sum_comm]
    simp_rw [mul_assoc,←mul_sum,vm,←sum_mul,asum,one_mul]

#print axioms private_coordinate_readout
#print axioms private_mixture_injective
#print axioms private_mixture_feasible
end
end MathProofs.FiniteMomentCompression
