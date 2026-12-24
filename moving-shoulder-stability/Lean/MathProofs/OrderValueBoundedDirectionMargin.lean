import MathProofs.OrderValueDirectionSequenceMargin
namespace OrderValue
open Set Filter Topology
noncomputable section

/-- Bounded, arbitrarily varying finite direction parameters inherit the
sharp first-order margin by subsequence extraction. -/
theorem compact_bounded_direction_margin {n:ℕ}(D:ℕ→FDirection n)(K Bnd:ℝ)(e:ℕ→ℝ)(g:ℕ→ℝ→ℝ)
    (h:∀ᶠ k in atTop,DirectionValid (D k) K)(Kp:0≤K)
    (hb:∀ᶠ k in atTop,∀ j,|D k j|≤Bnd)
    (ep:∀ᶠ k in atTop,0<e k)(et:Tendsto e atTop (𝓝 0))
    (gp:∀ᶠ k in atTop,FourthProfile (g k))
    (dlip:∀ᶠ k in atTop,StageLip (jointStageD (g k) (e k))):
    let s:=Real.sqrt (102:ℝ)
    let A:=fun k=>compactA s (D k) (e k)
    let B:=fun k=>compactB s (D k) (e k)
    let C:=fun k=>compactC (D k) (e k)
    let E:=fun k=>jointStageD (g k) (e k)
    (∀ᶠ k in atTop,∀ i:Fin 19,
       fourPanel (B k) (C k) (E k) i∈Icc (0:ℝ) K ∧
       fourPanel (A k) (C k) (E k) i∈Icc (0:ℝ) K ∧
       fourPanel (A k) (B k) (E k) i∈Icc (0:ℝ) K)→
    ∀ η>0,∀ᶠ k in atTop,
      0<r4F (A k) (B k) (C k) (E k) ∧ jointMargin/jointR0-η≤
       (h4F (A k) (B k) (C k) (E k)/r4F (A k) (B k) (C k) (E k)-jointRho)/e k:=by
  dsimp only
  let s:=Real.sqrt (102:ℝ)
  let A:=fun k=>compactA s (D k) (e k)
  let B:=fun k=>compactB s (D k) (e k)
  let C:=fun k=>compactC (D k) (e k)
  let E:=fun k=>jointStageD (g k) (e k)
  intro panel η ηp
  by_contra! H
  have bad:∃ᶠ k in atTop,¬(0<r4F (A k) (B k) (C k) (E k) ∧ jointMargin/jointR0-η≤
       (h4F (A k) (B k) (C k) (E k)/r4F (A k) (B k) (C k) (E k)-jointRho)/e k):=by
    exact Filter.not_eventually.mp H
  have bad':∃ᶠ k in atTop,(∀ j,|D k j|≤Bnd) ∧ ¬(0<r4F (A k) (B k) (C k) (E k) ∧ jointMargin/jointR0-η≤
       (h4F (A k) (B k) (C k) (E k)/r4F (A k) (B k) (C k) (E k)-jointRho)/e k):=bad.and_eventually hb |>.mono fun _ h=>⟨h.2,h.1⟩
  obtain ⟨φ,hφ,P⟩:=extraction_of_frequently_atTop bad'
  obtain ⟨d,ψ,hψ,lim,lim',_⟩:=finite_coordinate_subseq (fun k=>D (φ k)) Bnd (fun k j=>(P k).1 j)
  let σ:=φ ∘ ψ
  have hs:StrictMono σ:=hφ.comp hψ
  have ht:Tendsto σ atTop atTop:=hs.tendsto_atTop
  have Cn:=compact_sequence_margin (fun k=>D (σ k)) d K (fun k=>e (σ k)) (fun k=>g (σ k))
    (ht.eventually h) Kp lim' (ht.eventually ep) (et.comp ht) (ht.eventually gp) (ht.eventually dlip) (ht.eventually panel) η ηp
  obtain ⟨k,hk⟩:=Cn.exists
  exact (P (ψ k)).2 hk

#print axioms compact_bounded_direction_margin
end
end OrderValue
