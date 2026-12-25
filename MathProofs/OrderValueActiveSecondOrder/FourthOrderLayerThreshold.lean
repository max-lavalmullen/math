import MathProofs.OrderValueActiveSecondOrder.FourthOrderLayerBadMass
namespace OrderValue
namespace HeterogeneousSure
open Finset Filter Topology
noncomputable section
set_option maxHeartbeats 1500000

/-- A threshold with excessively high or low density puts the complete
lower or upper split layer into the bad-density set. -/
theorem split_threshold_bad_mass (k h:ℕ)(w q:Fin (k+h)→ℝ)(u a ε x:ℝ)
    (up:0<u)(w0:∀ i,0≤w i)
    (low:∀ i:Fin k,x≤q (Fin.castAdd h i))
    (high:∀ i:Fin h,q (Fin.natAdd k i)≤x):
    let B:=∑ i∈univ.filter (fun i=>ε≤|q i/u-a|),w i
    (a+ε≤x/u → (∑ i:Fin k,w (Fin.castAdd h i))≤B) ∧
    (x/u≤a-ε → (∑ i:Fin h,w (Fin.natAdd k i))≤B):=by
  dsimp only
  rw [sum_filter,Fin.sum_univ_add]
  constructor
  · intro H
    have A:∀ i:Fin k,ε≤|q (Fin.castAdd h i)/u-a|:=by
      intro i
      have p:=div_le_div_of_nonneg_right (low i) up.le
      exact (show ε≤q (Fin.castAdd h i)/u-a by linarith).trans (le_abs_self _)
    simp_rw [if_pos (A _)]
    have Z:0≤∑ i:Fin h,(if ε≤|q (Fin.natAdd k i)/u-a| then w (Fin.natAdd k i) else 0):=by
      apply sum_nonneg;intro i hi;split_ifs <;> first | exact w0 _ | exact le_rfl
    linarith
  · intro H
    have A:∀ i:Fin h,ε≤|q (Fin.natAdd k i)/u-a|:=by
      intro i
      have p:=div_le_div_of_nonneg_right (high i) up.le
      exact (show ε≤-(q (Fin.natAdd k i)/u-a) by linarith).trans (neg_le_abs _)
    simp_rw [if_pos (A _)]
    have Z:0≤∑ i:Fin k,(if ε≤|q (Fin.castAdd h i)/u-a| then w (Fin.castAdd h i) else 0):=by
      apply sum_nonneg;intro i hi;split_ifs <;> first | exact w0 _ | exact le_rfl
    linarith

/-- At every split height carrying a positive fraction of total height
on both sides, the threshold high-label density is asymptotically alpha*u.
Only the first two no-hit moments are needed. -/
theorem layer_threshold_limit (k h:ℕ→ℕ)(w q:∀ n,Fin (k n+h n)→ℝ)
    (u:ℕ→ℝ)(r:ℕ→ℕ)(α s:ℝ)(ap:0<α)(sp:0<s)(s1:s<1)
    (x:ℕ→ℝ)(U:Tendsto u atTop (𝓝 0))(up:∀ᶠ n in atTop,0<u n)
    (R:Tendsto (fun n=>(r n:ℝ)*u n) atTop (𝓝 1))
    (bounds:∀ᶠ n in atTop,(∀ i,0≤w n i) ∧ (∑ i,w n i=1) ∧
      (∀ i,0≤q n i ∧ q n i≤1))
    (split:∀ᶠ n in atTop,
      (∀ i:Fin (k n),x n≤q n (Fin.castAdd (h n) i)) ∧
      (∀ i:Fin (h n),q n (Fin.natAdd (k n) i)≤x n) ∧
      (∑ i:Fin (k n),w n (Fin.castAdd (h n) i))=s ∧
      (∑ i:Fin (h n),w n (Fin.natAdd (k n) i))=1-s)
    (first:Tendsto (fun n=>∑ i,w n i*(1-q n i)^(r n)) atTop (𝓝 (Real.exp (-α))))
    (second:Tendsto (fun n=>∑ i,w n i*((1-q n i)^(r n))^2) atTop (𝓝 ((Real.exp (-α))^2))):
    Tendsto (fun n=>x n/u n) atTop (𝓝 α):=by
  apply Metric.tendsto_nhds.2
  intro ε ep
  let e:=min ε (α/2)
  have e0:0<e:=lt_min ep (by positivity)
  have ea:e<α:=lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have mass:=layer_bad_mass_limit w q u r α ap U up R bounds first second e e0 ea
  have sm:0<min s (1-s):=lt_min sp (by linarith)
  filter_upwards [bounds,up,split,mass.eventually_lt_const sm] with n H P S B
  have K:=split_threshold_bad_mass (k n) (h n) (w n) (q n) (u n) α e (x n) P H.1 S.1 S.2.1
  have E:|x n/u n-α|<e:=by
    by_contra! h
    rw [le_abs] at h
    rcases h with h|h
    · have C:=K.1 (by linarith : α+e≤x n/u n)
      rw [S.2.2.1] at C
      linarith only [C,B,min_le_left s (1-s)]
    · have C:=K.2 (by linarith : x n/u n≤α-e)
      rw [S.2.2.2] at C
      linarith only [C,B,min_le_right s (1-s)]
  rw [Real.dist_eq]
  exact E.trans_le (min_le_left _ _)

#print axioms split_threshold_bad_mass
#print axioms layer_threshold_limit
end
end HeterogeneousSure
end OrderValue
