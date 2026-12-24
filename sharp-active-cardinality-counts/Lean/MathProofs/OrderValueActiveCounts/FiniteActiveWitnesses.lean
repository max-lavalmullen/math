import MathProofs.OrderValueHeterogeneousSure.RepeatedActual
namespace OrderValue
namespace HeterogeneousSure
open Finset
noncomputable section

theorem active_3_sharpness (ε:ℝ)(he:0<ε):
    ∃ (X:Law 2)(B:NNReal),
      let x:Fin 5:=0
      let b:Fin 5:=1
      let c:=repeatedSure b B
      let G:=oneRandomStages (stop X) c x
      0<revealedOrder G ∧
      (activeSet (stop X) B c (((univ:Finset (Fin 5)).erase x).erase b)).card=3 ∧
      hiddenOrder G/revealedOrder G<131/136+ε:=by
  obtain ⟨X,B,R,A,H⟩:=actual_repeated_near 3 2 ε he
  have L:loss 3 2=5/136:=by rw [loss_closed _ _ (by norm_num)];norm_num
  rw [L] at H
  refine ⟨X,B,R,A,?_⟩
  convert H using 1 <;> ring

#print axioms active_3_sharpness

theorem active_4_sharpness (ε:ℝ)(he:0<ε):
    ∃ (X:Law 2)(B:NNReal),
      let x:Fin 6:=0
      let b:Fin 6:=1
      let c:=repeatedSure b B
      let G:=oneRandomStages (stop X) c x
      0<revealedOrder G ∧
      (activeSet (stop X) B c (((univ:Finset (Fin 6)).erase x).erase b)).card=4 ∧
      hiddenOrder G/revealedOrder G<198/205+ε:=by
  obtain ⟨X,B,R,A,H⟩:=actual_repeated_near 4 2 ε he
  have L:loss 4 2=7/205:=by rw [loss_closed _ _ (by norm_num)];norm_num
  rw [L] at H
  refine ⟨X,B,R,A,?_⟩
  convert H using 1 <;> ring

#print axioms active_4_sharpness

theorem active_5_sharpness (ε:ℝ)(he:0<ε):
    ∃ (X:Law 2)(B:NNReal),
      let x:Fin 7:=0
      let b:Fin 7:=1
      let c:=repeatedSure b B
      let G:=oneRandomStages (stop X) c x
      0<revealedOrder G ∧
      (activeSet (stop X) B c (((univ:Finset (Fin 7)).erase x).erase b)).card=5 ∧
      hiddenOrder G/revealedOrder G<31/32+ε:=by
  obtain ⟨X,B,R,A,H⟩:=actual_repeated_near 5 2 ε he
  have L:loss 5 2=1/32:=by rw [loss_closed _ _ (by norm_num)];norm_num
  rw [L] at H
  refine ⟨X,B,R,A,?_⟩
  convert H using 1 <;> ring

#print axioms active_5_sharpness

theorem active_6_sharpness (ε:ℝ)(he:0<ε):
    ∃ (X:Law 2)(B:NNReal),
      let x:Fin 8:=0
      let b:Fin 8:=1
      let c:=repeatedSure b B
      let G:=oneRandomStages (stop X) c x
      0<revealedOrder G ∧
      (activeSet (stop X) B c (((univ:Finset (Fin 8)).erase x).erase b)).card=6 ∧
      hiddenOrder G/revealedOrder G<34/35+ε:=by
  obtain ⟨X,B,R,A,H⟩:=actual_repeated_near 6 3 ε he
  have L:loss 6 3=1/35:=by rw [loss_closed _ _ (by norm_num)];norm_num
  rw [L] at H
  refine ⟨X,B,R,A,?_⟩
  convert H using 1 <;> ring

#print axioms active_6_sharpness

theorem active_7_sharpness (ε:ℝ)(he:0<ε):
    ∃ (X:Law 2)(B:NNReal),
      let x:Fin 9:=0
      let b:Fin 9:=1
      let c:=repeatedSure b B
      let G:=oneRandomStages (stop X) c x
      0<revealedOrder G ∧
      (activeSet (stop X) B c (((univ:Finset (Fin 9)).erase x).erase b)).card=7 ∧
      hiddenOrder G/revealedOrder G<329/338+ε:=by
  obtain ⟨X,B,R,A,H⟩:=actual_repeated_near 7 3 ε he
  have L:loss 7 3=9/338:=by rw [loss_closed _ _ (by norm_num)];norm_num
  rw [L] at H
  refine ⟨X,B,R,A,?_⟩
  convert H using 1 <;> ring

#print axioms active_7_sharpness

theorem active_8_sharpness (ε:ℝ)(he:0<ε):
    ∃ (X:Law 2)(B:NNReal),
      let x:Fin 10:=0
      let b:Fin 10:=1
      let c:=repeatedSure b B
      let G:=oneRandomStages (stop X) c x
      0<revealedOrder G ∧
      (activeSet (stop X) B c (((univ:Finset (Fin 10)).erase x).erase b)).card=8 ∧
      hiddenOrder G/revealedOrder G<275/282+ε:=by
  obtain ⟨X,B,R,A,H⟩:=actual_repeated_near 8 3 ε he
  have L:loss 8 3=7/282:=by rw [loss_closed _ _ (by norm_num)];norm_num
  rw [L] at H
  refine ⟨X,B,R,A,?_⟩
  convert H using 1 <;> ring

#print axioms active_8_sharpness
end
end HeterogeneousSure
end OrderValue
