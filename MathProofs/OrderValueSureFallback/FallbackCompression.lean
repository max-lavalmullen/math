import MathProofs.OrderValueSureFallback.FallbackFamily
namespace Fallback
open OrderValue ManySure MeasureTheory Finset Filter Topology Set
noncomputable section

def triPanel (F : Fin 3→ℝ→ℝ) (i : Fin 3) : Fin 6→ℝ :=
  ![1,F (i+1) 1,F (i+2) 1,F (i+1) (F (i+2) 1),F (i+2) (F (i+1) 1),
    (F (i+1) (F (i+2) 1)+F (i+2) (F (i+1) 1))/2]

theorem tri_panel_exact (F G : Fin 3→ℝ→ℝ)
    (H:∀ i j,G i (triPanel F i j)=F i (triPanel F i j)) :
    baseHidden G Finset.univ=baseHidden F Finset.univ ∧
    baseRevealed G Finset.univ=baseRevealed F Finset.univ := by
  have E : (Finset.univ:Finset (Fin 3))={0,1,2}:=by decide
  have h0 : ∀ i,G i 1=F i 1:=by intro i;exact H i 0
  have h1 : ∀ i,G i (F (i+1) 1)=F i (F (i+1) 1):=by intro i;exact H i 1
  have h2 : ∀ i,G i (F (i+2) 1)=F i (F (i+2) 1):=by intro i;exact H i 2
  have h3 : ∀ i,G i (F (i+1) (F (i+2) 1))=F i (F (i+1) (F (i+2) 1)):=by intro i;exact H i 3
  have h4 : ∀ i,G i (F (i+2) (F (i+1) 1))=F i (F (i+2) (F (i+1) 1)):=by intro i;exact H i 4
  have h5 : ∀ i,G i ((F (i+1) (F (i+2) 1)+F (i+2) (F (i+1) 1))/2)=
      F i ((F (i+1) (F (i+2) 1)+F (i+2) (F (i+1) 1))/2):=by intro i;exact H i 5
  have a01 : G 0 (F 1 1)=F 0 (F 1 1):=h1 0
  have a02 : G 0 (F 2 1)=F 0 (F 2 1):=h2 0
  have a10 : G 1 (F 0 1)=F 1 (F 0 1):=h2 1
  have a12 : G 1 (F 2 1)=F 1 (F 2 1):=h1 1
  have a20 : G 2 (F 0 1)=F 2 (F 0 1):=h1 2
  have a21 : G 2 (F 1 1)=F 2 (F 1 1):=h2 2
  have b012 : G 0 (F 1 (F 2 1))=F 0 (F 1 (F 2 1)):=h3 0
  have b021 : G 0 (F 2 (F 1 1))=F 0 (F 2 (F 1 1)):=h4 0
  have b102 : G 1 (F 0 (F 2 1))=F 1 (F 0 (F 2 1)):=h4 1
  have b120 : G 1 (F 2 (F 0 1))=F 1 (F 2 (F 0 1)):=h3 1
  have b201 : G 2 (F 0 (F 1 1))=F 2 (F 0 (F 1 1)):=h3 2
  have b210 : G 2 (F 1 (F 0 1))=F 2 (F 1 (F 0 1)):=h4 2
  have c0 : G 0 ((F 1 (F 2 1)+F 2 (F 1 1))/2)=F 0 ((F 1 (F 2 1)+F 2 (F 1 1))/2):=h5 0
  have c1 : G 1 ((F 0 (F 2 1)+F 2 (F 0 1))/2)=F 1 ((F 0 (F 2 1)+F 2 (F 0 1))/2):=by
    rw [add_comm];exact h5 1
  have c2 : G 2 ((F 0 (F 1 1)+F 1 (F 0 1))/2)=F 2 ((F 0 (F 1 1)+F 1 (F 0 1))/2):=h5 2
  rw [E,hidden_three _ 0 1 2 (by decide) (by decide) (by decide),hidden_three _ 0 1 2 (by decide) (by decide) (by decide),
    revealed_three _ 0 1 2 (by decide) (by decide) (by decide),revealed_three _ 0 1 2 (by decide) (by decide) (by decide),
    h0 0,h0 1,h0 2,a01,a02,a10,a12,a20,a21,b012,b021,b102,b120,b201,b210,c0,c1,c2]
  exact ⟨rfl,rfl⟩

theorem fallback_four_support {Ω : Fin 3→Type*} [∀ i,MeasurableSpace (Ω i)]
    (P : ∀ i,Measure (Ω i)) [∀ i,IsProbabilityMeasure (P i)]
    (X : ∀ i,Ω i→ℝ)
    (hX : ∀ i,Measurable (X i)) (iX : ∀ i,Integrable (X i) (P i))
    (nX : ∀ i,∀ᵐ t ∂P i,0≤X i t)
    (mX : ∀ i,integralStage (P i) (X i) 0=1) :
    let F (i : Fin 3) := integralStage (P i) (X i)
    ∃ Y : Fin 3→Law 4, (∀ i,mu (Y i)=1) ∧
      baseHidden (fun i=>stop (Y i)) Finset.univ=baseHidden F Finset.univ ∧
      baseRevealed (fun i=>stop (Y i)) Finset.univ=baseRevealed F Finset.univ := by
  dsimp only
  let F (i : Fin 3) := integralStage (P i) (X i)
  choose Y M H using (fun i=>integral_stage_sharp_any_panel_ae (P i) (X i)
      (hX i) (iX i) (nX i) (triPanel F i))
  have J:=tri_panel_exact F (fun i=>stop (Y i)) H
  exact ⟨Y,fun i=>(M i).trans (mX i),J⟩

def fourBaseSet : Set ℝ :=
  {z | ∃ Y : Fin 3→Law 4, (∀ i,mu (Y i)=1) ∧ z=baseRetention (fun i=>stop (Y i))}

theorem fourBaseSet_exact : fourBaseSet=baseSet (lawFamily 3) := by
  ext z
  constructor
  · rintro ⟨Y,hm,rfl⟩
    exact ⟨(fun i=>stop (Y i)),finite_family _ (fun i=>⟨4,Y i,hm i,rfl⟩),rfl⟩
  · rintro ⟨F,hF,rfl⟩
    choose P hP X hX iX nX mX EF using hF
    letI : ∀ i,IsProbabilityMeasure (P i):=hP
    obtain ⟨Y,M,H,R⟩:=fallback_four_support P X hX iX nX mX
    have E : F=(fun i=>integralStage (P i) (X i)):=funext EF
    refine ⟨Y,M,?_⟩
    rw [E]
    unfold baseRetention
    rw [H,R]

#print axioms fallback_four_support
#print axioms fourBaseSet_exact
end
end Fallback
