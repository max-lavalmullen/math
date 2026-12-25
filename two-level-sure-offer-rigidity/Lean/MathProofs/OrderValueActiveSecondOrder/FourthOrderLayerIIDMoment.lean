import MathProofs.OrderValueActiveSecondOrder.FourthOrderLayerMomentConcentration
import MathProofs.OrderValueActiveSecondOrder.FourthOrderLayerRepresentation
namespace OrderValue
namespace HeterogeneousSure
open Finset Filter Topology
noncomputable section
set_option maxHeartbeats 1500000

/-- With-replacement no-hit moments approximate the exact finite population
no-hit mixture, uniformly over all layer sizes. -/
theorem weighted_noHit_replacement {ι:Type*} (U:Finset ι)(w:ι→ℝ)(l:ι→ℕ)
    (m r:ℕ)(mp:0<m)(rm:r<m)(lm:∀ i∈U,l i≤m)
    (w0:∀ i∈U,0≤w i)(w1:∑ i∈U,w i=1):
    let q i:=((m:ℝ)-(l i:ℝ))/(m:ℝ)
    0≤(∑ i∈U,w i*(1-q i)^r)-(∑ i∈U,w i*noHitLow (l i) m r) ∧
    (∑ i∈U,w i*(1-q i)^r)-(∑ i∈U,w i*noHitLow (l i) m r)≤
      (r:ℝ)^2/((m:ℝ)-(r:ℝ)):=by
  dsimp only
  let q i:=((m:ℝ)-(l i:ℝ))/(m:ℝ)
  have mpR:0<(m:ℝ):=by exact_mod_cast mp
  have E:∀ i∈U,1-q i=(l i:ℝ)/(m:ℝ):=by
    intro i hi
    dsimp [q];field_simp <;> ring
  have e0:0≤(r:ℝ)^2/((m:ℝ)-(r:ℝ)):=by
    apply div_nonneg (sq_nonneg _)
    exact sub_nonneg.mpr (by exact_mod_cast rm.le)
  constructor
  · apply sub_nonneg.mpr
    apply sum_le_sum
    intro i hi
    rw [E i hi]
    exact mul_le_mul_of_nonneg_left (noHitLow_power_le (l i) m r (lm i hi) rm.le mp) (w0 i hi)
  · rw [←sum_sub_distrib]
    calc
      _=∑ i∈U,w i*((1-q i)^r-noHitLow (l i) m r):=by
        apply sum_congr rfl;intro i hi;ring
      _≤∑ i∈U,w i*((r:ℝ)^2/((m:ℝ)-(r:ℝ))):=by
        apply sum_le_sum
        intro i hi
        apply mul_le_mul_of_nonneg_left _ (w0 i hi)
        rw [E i hi]
        apply (hypergeom_noHit_error m (l i) r (lm i hi) rm mp).trans
        have q1:q i≤1:=by dsimp [q];apply (div_le_one mpR).mpr;linarith only [Nat.cast_nonneg (α:=ℝ) (l i)]
        change q i*(r:ℝ)^2/((m:ℝ)-(r:ℝ))≤_
        rw [mul_div_assoc]
        simpa using mul_le_mul_of_nonneg_right q1 e0
      _=_:=by rw [←sum_mul,w1,one_mul]

/-- Passing from exact sampled maxima to iid no-hit moments at any
mesoscopic sequence of ranks. -/
theorem layer_noHit_family {k:ℕ→ℕ}(w:∀ n,Fin (k n)→ℝ)(l:∀ n,Fin (k n)→ℕ)
    (m r:ℕ→ℕ)(z:ℝ)
    (bounds:∀ᶠ n in atTop,0<m n ∧ r n<m n ∧
      (∀ i,l n i≤m n) ∧ (∀ i,0≤w n i) ∧ ∑ i,w n i=1)
    (err:Tendsto (fun n=>(r n:ℝ)^2/((m n:ℝ)-(r n:ℝ))) atTop (𝓝 0))
    (miss:Tendsto (fun n=>∑ i,w n i*noHitLow (l n i) (m n) (r n)) atTop (𝓝 z)):
    Tendsto (fun n=>∑ i,w n i*(1-((m n:ℝ)-(l n i:ℝ))/(m n:ℝ))^(r n)) atTop (𝓝 z):=by
  have D:Tendsto (fun n=>(∑ i,w n i*(1-((m n:ℝ)-(l n i:ℝ))/(m n:ℝ))^(r n))-
      (∑ i,w n i*noHitLow (l n i) (m n) (r n))) atTop (𝓝 0):=by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds err
    · filter_upwards [bounds] with n H
      exact (weighted_noHit_replacement univ (w n) (l n) (m n) (r n) H.1 H.2.1
        (fun i _=>H.2.2.1 i) (fun i _=>H.2.2.2.1 i) H.2.2.2.2).1
    · filter_upwards [bounds] with n H
      exact (weighted_noHit_replacement univ (w n) (l n) (m n) (r n) H.1 H.2.1
        (fun i _=>H.2.2.1 i) (fun i _=>H.2.2.2.1 i) H.2.2.2.2).2
  apply (show Tendsto _ atTop (𝓝 z) by simpa only [zero_add] using D.add miss).congr
  intro n
  ring

#print axioms weighted_noHit_replacement
#print axioms layer_noHit_family
end
end HeterogeneousSure
end OrderValue
