import MathProofs.OrderValueActiveSecondOrder.ThirdOrderGeometricLimit
namespace OrderValue
namespace HeterogeneousSure
open Filter Topology Finset
noncomputable section
set_option maxHeartbeats 1500000

/-- Limit transfer for the joint hidden/revealed mesoscopic estimate.
This lemma isolates the exponential transient from the population and
crossing-rank estimates. -/
theorem exact_mesoscopic_limit_transfer (w M Y p q C E lam S:ℕ→ℝ)(k:ℕ→ℕ)
    (b γ L l:ℝ)(bp:0<b)(b2:b^2=2/5)(γn:0≤γ)(Lp:0<L)
    (hw:Tendsto w atTop atTop)
    (hk:Tendsto (fun n=>(k n:ℝ)/w n) atTop (𝓝 L))
    (hM:Tendsto (fun n=>w n^2*M n) atTop (𝓝 (1/b)))
    (hY:Tendsto (fun n=>w n^3*Y n) atTop (𝓝 γ))
    (hσ:Tendsto (fun n=>w n*q n) atTop (𝓝 (b*γ)))
    (σ01:∀ᶠ n in atTop,0≤q n ∧ q n≤1)
    (hp:Tendsto (fun n=>w n*(k n:ℝ)*p n) atTop (𝓝 0))
    (hC:Tendsto C atTop (𝓝 (b/2)))
    (hE:Tendsto E atTop (𝓝 (1/(5*b))))
    (hlam:Tendsto lam atTop (𝓝 (2/5)))
    (hS:Tendsto S atTop (𝓝 (5/2*l)))
    (h:∀ᶠ n in atTop,
      (C n+E n)*(w n*(k n:ℝ)*p n+w n^2*M n*((∑ j∈range (k n),(1-q n)^(j+1))/w n))+
       C n*w n*(k n:ℝ)*(0:ℝ)+(5*lam n/2)*(w n^3*Y n)≤S n):
    mesoscopicIntegral b γ L+γ≤5/2*l:=by
  have B:=geometric_transient_limit w q k L (b*γ) Lp (mul_nonneg bp.le γn) hw hk hσ σ01
  have G:Tendsto (fun n=>(∑ j∈range (k n),(1-q n)^(j+1))/w n) atTop (𝓝 (mesoscopicIntegral b γ L)):=by
    convert B using 1
    unfold mesoscopicIntegral
    by_cases H:γ=0
    · simp [H]
    · have J:b*γ≠0:=mul_ne_zero bp.ne' H
      rw [if_neg H,if_neg J]
      congr 2
      ring
  have H0:Tendsto (fun n=>(C n+E n)*(w n*(k n:ℝ)*p n+w n^2*M n*((∑ j∈range (k n),(1-q n)^(j+1))/w n))+
       (5*lam n/2)*(w n^3*Y n)) atTop
      (𝓝 ((b/2+1/(5*b))*(0+(1/b)*mesoscopicIntegral b γ L)+(5*(2/5)/2)*γ)):=by
    exact ((hC.add hE).mul (hp.add (hM.mul G))).add (((tendsto_const_nhds.mul hlam).div_const 2).mul hY)
  have L0:=le_of_tendsto_of_tendsto H0 hS (h.mono fun n H=>by simpa using H)
  have I:(b/2+1/(5*b))*(1/b)=1:=by
    field_simp [bp.ne'];nlinarith only [b2]
  rw [zero_add,←mul_assoc,I,one_mul] at L0
  norm_num at L0
  exact L0

/-- The extra hidden-chord correction tends to zero as well; combine
both vanishing terms before passing to the exact scalar bound. -/
theorem exact_mesoscopic_limit_transfer_full (w M Y p u C E lam S:ℕ→ℝ)(k:ℕ→ℕ)
    (b γ L l:ℝ)(bp:0<b)(b2:b^2=2/5)(γn:0≤γ)(Lp:0<L)
    (hw:Tendsto w atTop atTop)
    (hk:Tendsto (fun n=>(k n:ℝ)/w n) atTop (𝓝 L))
    (hM:Tendsto (fun n=>w n^2*M n) atTop (𝓝 (1/b)))
    (hY:Tendsto (fun n=>w n^3*Y n) atTop (𝓝 γ))
    (q:ℕ→ℝ)(hσ:Tendsto (fun n=>w n*q n) atTop (𝓝 (b*γ)))
    (σ01:∀ᶠ n in atTop,0≤q n ∧ q n≤1)
    (hp:Tendsto (fun n=>w n*(k n:ℝ)*p n) atTop (𝓝 0))
    (hu:Tendsto (fun n=>w n*(k n:ℝ)*u n) atTop (𝓝 0))
    (hC:Tendsto C atTop (𝓝 (b/2)))
    (hE:Tendsto E atTop (𝓝 (1/(5*b))))
    (hlam:Tendsto lam atTop (𝓝 (2/5)))
    (hS:Tendsto S atTop (𝓝 (5/2*l)))
    (h:∀ᶠ n in atTop,
      (C n+E n)*(w n*(k n:ℝ)*p n+w n^2*M n*((∑ j∈range (k n),(1-q n)^(j+1))/w n))+
       C n*w n*(k n:ℝ)*u n+(5*lam n/2)*(w n^3*Y n)≤S n):
    mesoscopicIntegral b γ L+γ≤5/2*l:=by
  let S' n:=S n-C n*(w n*(k n:ℝ)*u n)
  have hS':Tendsto S' atTop (𝓝 (5/2*l)):=by simpa [S'] using hS.sub (hC.mul hu)
  apply exact_mesoscopic_limit_transfer w M Y p q C E lam S' k b γ L l bp b2 γn Lp hw hk hM hY hσ σ01 hp hC hE hlam hS'
  filter_upwards [h] with n H
  dsimp [S']
  ring_nf at H ⊢
  linarith only [H]

#print axioms exact_mesoscopic_limit_transfer
#print axioms exact_mesoscopic_limit_transfer_full
end
end HeterogeneousSure
end OrderValue
