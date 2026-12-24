import MathProofs.OrderValueCompactKnotTangent
import Mathlib.Data.Fin.Tuple.Sort
namespace OrderValue
open Finset MeasureTheory
noncomputable section

/-- Sorting is internal; the probability coordinates remain on the
original labelled grid, even when some cutoff values coincide. -/
theorem finite_labelled_compact_match {n m:ℕ}(X:Law m)(g:Fin (n+1)→ℝ)(K:ℝ)
    (lo:∀ i,0≤g i)(hi:∀ i,g i≤K)(z0:∃ i,g i=0)(zK:∃ i,g i=K):
    ∃ (w:Fin (n+1)→ℝ)(z:ℝ), (∀ i,0≤w i) ∧ (∑ i,w i)=1 ∧
      0≤z ∧ z=stop X K-K ∧ ∀ j,stop X (g j)=z+∑ i,w i*max (g i) (g j):=by
  let σ:=Tuple.sort g
  let h:=g ∘ σ
  have hm:Monotone h:=Tuple.monotone_sort g
  have h0:h 0=0:=by
    obtain ⟨i,hi0⟩:=z0
    have H:=hm (Fin.zero_le (σ.symm i))
    change g (σ 0)≤g (σ (σ.symm i)) at H
    rw [σ.apply_symm_apply,hi0] at H
    exact le_antisymm H (lo _)
  have hK:h (Fin.last n)=K:=by
    obtain ⟨i,hiK⟩:=zK
    have H:=hm (Fin.le_last (σ.symm i))
    change g (σ (σ.symm i))≤g (σ (Fin.last n)) at H
    rw [σ.apply_symm_apply,hiK] at H
    exact le_antisymm (hi _) H
  obtain ⟨w,z,wp,wm,zp,zv,E⟩:=finite_compact_knot_match X h hm h0
  let v:=fun i=>w (σ.symm i)
  have V:∀ j,stop X (g j)=z+∑ i,v i*max (g i) (g j):=by
    intro j
    have H:=E (σ.symm j)
    change stop X (g (σ (σ.symm j)))=z+∑ i,w i*max (g (σ i)) (g (σ (σ.symm j))) at H
    simp only [Equiv.apply_symm_apply] at H
    rw [H]
    congr 1
    have J:=Equiv.sum_comp σ (fun i=>v i*max (g i) (g j))
    simpa [v] using J
  refine ⟨v,z,fun i=>wp _,?_,zp,by rwa [hK] at zv,V⟩
  exact ((Equiv.sum_comp σ.symm w).trans wm)

theorem integral_labelled_compact_match {Ω:Type*}[MeasurableSpace Ω](P:Measure Ω)[IsProbabilityMeasure P]
    (X:Ω→ℝ)(hx:Measurable X)(ix:Integrable X P)(nx:∀ w,0≤X w)
    {n:ℕ}(g:Fin (n+1)→ℝ)(K:ℝ)(lo:∀ i,0≤g i)(hi:∀ i,g i≤K)
    (z0:∃ i,g i=0)(zK:∃ i,g i=K):
    ∃ (w:Fin (n+1)→ℝ)(z:ℝ), (∀ i,0≤w i) ∧ (∑ i,w i)=1 ∧
      0≤z ∧ z=integralStage P X K-K ∧ ∀ j,integralStage P X (g j)=z+∑ i,w i*max (g i) (g j):=by
  obtain ⟨Y,_,H⟩:=integral_stage_exact_linear_panel P X hx ix nx g
  obtain ⟨w,z,wp,wm,zp,zv,E⟩:=finite_labelled_compact_match Y g K lo hi z0 zK
  obtain ⟨j,hj⟩:=zK
  have Q:=H j
  rw [hj] at Q
  refine ⟨w,z,wp,wm,zp,by rwa [Q] at zv,?_⟩
  intro j
  rw [←H j]
  exact E j

#print axioms finite_labelled_compact_match
#print axioms integral_labelled_compact_match
end
end OrderValue
