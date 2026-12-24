import MathProofs.OrderValueActiveSecondOrder.ThirdOrderGeometricLimit
namespace OrderValue
namespace HeterogeneousSure
open Filter Topology Finset
noncomputable section
set_option maxHeartbeats 1500000

/-- Limits of the two rank costs retain the individual contributions,
not only their weighted sum. -/
theorem individual_mesoscopic_limit_transfer (w M p u C E A D σ:ℕ→ℝ)(k:ℕ→ℕ)
    (b γ L a d:ℝ)(bp:0<b)(γn:0≤γ)(Lp:0<L)
    (hw:Tendsto w atTop atTop)
    (hk:Tendsto (fun n=>(k n:ℝ)/w n) atTop (𝓝 L))
    (hM:Tendsto (fun n=>w n^2*M n) atTop (𝓝 (1/b)))
    (hσ:Tendsto (fun n=>w n*σ n) atTop (𝓝 (b*γ)))
    (σ01:∀ᶠ n in atTop,0≤σ n ∧ σ n≤1)
    (hp:Tendsto (fun n=>w n*(k n:ℝ)*p n) atTop (𝓝 0))
    (hu:Tendsto (fun n=>w n*(k n:ℝ)*u n) atTop (𝓝 0))
    (hC:Tendsto C atTop (𝓝 (b/2)))
    (hE:Tendsto E atTop (𝓝 (1/(2*b))))
    (hA:Tendsto A atTop (𝓝 a))(hD:Tendsto D atTop (𝓝 d))
    (h:∀ᶠ n in atTop,
      let U:=w n*(k n:ℝ)*p n+w n^2*M n*((∑ j∈range (k n),(1-σ n)^(j+1))/w n)
      C n*(U+w n*(k n:ℝ)*u n)≤A n ∧ E n*U≤D n):
    mesoscopicIntegral b γ L/2≤a ∧ mesoscopicIntegral b γ L/(2*b^2)≤d:=by
  have B:=geometric_transient_limit w σ k L (b*γ) Lp (mul_nonneg bp.le γn) hw hk hσ σ01
  have G:Tendsto (fun n=>(∑ j∈range (k n),(1-σ n)^(j+1))/w n) atTop (𝓝 (mesoscopicIntegral b γ L)):=by
    convert B using 1
    unfold mesoscopicIntegral
    by_cases H:γ=0
    · simp [H]
    · have J:b*γ≠0:=mul_ne_zero bp.ne' H
      rw [if_neg H,if_neg J]
      congr 2
      ring
  let U n:=w n*(k n:ℝ)*p n+w n^2*M n*((∑ j∈range (k n),(1-σ n)^(j+1))/w n)
  have UT:Tendsto U atTop (𝓝 ((1/b)*mesoscopicIntegral b γ L)):=by simpa [U] using hp.add (hM.mul G)
  have AT:Tendsto (fun n=>C n*(U n+w n*(k n:ℝ)*u n)) atTop (𝓝 (mesoscopicIntegral b γ L/2)):=by
    convert hC.mul (UT.add hu) using 1
    field_simp [bp.ne'] <;> ring <;> simp
  have DT:Tendsto (fun n=>E n*U n) atTop (𝓝 (mesoscopicIntegral b γ L/(2*b^2))):=by
    convert hE.mul UT using 1
    field_simp [bp.ne'] <;> ring <;> simp
  exact ⟨le_of_tendsto_of_tendsto AT hA (h.mono fun _ I=>I.1),le_of_tendsto_of_tendsto DT hD (h.mono fun _ I=>I.2)⟩

#print axioms individual_mesoscopic_limit_transfer
end
end HeterogeneousSure
end OrderValue
