import MathProofs.OrderValueMomentPanelCompression
namespace OrderValue
open MeasureTheory Filter Set Finset
noncomputable section

/-- All horizon payoffs and means survive cell-mean compression, and no
 marginal's higher moment increases. -/
theorem integral_moment_horizon_exact_reduction {n:ℕ}
    (Ω:Fin n→Type*) [∀ i,MeasurableSpace (Ω i)]
    (P:∀ i,Measure (Ω i)) [∀ i,IsProbabilityMeasure (P i)]
    (X:∀ i,Ω i→ℝ) (q:ℝ) (hq:0<q)
    (hx:∀ i,Measurable (X i)) (ix:∀ i,Integrable (X i) (P i))
    (px:∀ i,∀ᵐ x ∂P i,0≤X i x) (im:∀ i,Integrable (fun x=>X i x^(q+1)) (P i)):
    let F (i:Fin n):=integralStage (P i) (X i)
    ∃ Y:Fin n→Law (horizonPanelBound n+1),
      (∀ i,mu (Y i)=F i 0) ∧
      (∀ i,panelPowerMoment (Y i) (q+1)≤∫ x,X i x^(q+1) ∂P i) ∧
      hiddenOrder (fun i=>stop (Y i))=hiddenOrder F ∧
      revealedOrder (fun i=>stop (Y i))=revealedOrder F:=by
  classical
  dsimp only
  let F (i:Fin n):=integralStage (P i) (X i)
  let L(i:Fin n):=(horizonPanel F i).toList
  have B (i:Fin n):(L i).length≤horizonPanelBound n:=by
    simpa [L] using horizon_panel_card F i
  let t (i:Fin n)(j:Fin (horizonPanelBound n)):ℝ:=
    if h:j.val<(L i).length then (L i).get ⟨j.val,h⟩ else 0
  choose Y M E H using fun i=>integral_power_exact_linear_panel_ae (P i) (X i)
    (hx i) (ix i) q hq (im i) (px i) (t i)
  let G(i:Fin n):=stop (Y i)
  have C (i:Fin n):G i 0=F i 0:=(stop_zero_eq (Y i)).trans (E i)
  have A (i:Fin n)(u:ℝ)(hu:u∈horizonPanel F i):G i u=F i u:=by
    have hu':u∈L i:=by simpa [L] using hu
    obtain ⟨j,hj⟩:=List.mem_iff_get.1 hu'
    let j':Fin (horizonPanelBound n):=⟨j.val,lt_of_lt_of_le j.isLt (B i)⟩
    have T:t i j'=u:=by
      unfold t
      simp only [j',j.isLt,dif_pos]
      exact hj
    simpa only [T] using H i j'
  have V:=order_values_eq_of_horizonPanel F G C A
  exact ⟨Y,E,M,V.1,V.2⟩

#print axioms integral_moment_horizon_exact_reduction
end
end OrderValue
