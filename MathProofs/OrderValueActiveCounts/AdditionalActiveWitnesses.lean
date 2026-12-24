import MathProofs.OrderValueHeterogeneousSure.RepeatedActual
namespace OrderValue
namespace HeterogeneousSure
open Finset
noncomputable section

theorem active_9_sharpness (ε:ℝ)(he:0<ε):
    ∃ (X:Law 2)(B:NNReal),
      let x:Fin 11:=0
      let b:Fin 11:=1
      let c:=repeatedSure b B
      let G:=oneRandomStages (stop X) c x
      0<revealedOrder G ∧
      (activeSet (stop X) B c (((univ:Finset (Fin 11)).erase x).erase b)).card=9 ∧
      hiddenOrder G/revealedOrder G<337/345+ε:=by
  obtain ⟨X,B,R,A,H⟩:=actual_repeated_near 9 3 ε he
  have L:loss 9 3=8/345:=by rw [loss_closed _ _ (by norm_num)];norm_num
  rw [L] at H
  refine ⟨X,B,R,A,?_⟩
  convert H using 1 <;> ring

#print axioms active_9_sharpness

theorem active_10_sharpness (ε:ℝ)(he:0<ε):
    ∃ (X:Law 2)(B:NNReal),
      let x:Fin 12:=0
      let b:Fin 12:=1
      let c:=repeatedSure b B
      let G:=oneRandomStages (stop X) c x
      0<revealedOrder G ∧
      (activeSet (stop X) B c (((univ:Finset (Fin 12)).erase x).erase b)).card=10 ∧
      hiddenOrder G/revealedOrder G<1216/1243+ε:=by
  obtain ⟨X,B,R,A,H⟩:=actual_repeated_near 10 3 ε he
  have L:loss 10 3=27/1243:=by rw [loss_closed _ _ (by norm_num)];norm_num
  rw [L] at H
  refine ⟨X,B,R,A,?_⟩
  convert H using 1 <;> ring

#print axioms active_10_sharpness

theorem active_11_sharpness (ε:ℝ)(he:0<ε):
    ∃ (X:Law 2)(B:NNReal),
      let x:Fin 13:=0
      let b:Fin 13:=1
      let c:=repeatedSure b B
      let G:=oneRandomStages (stop X) c x
      0<revealedOrder G ∧
      (activeSet (stop X) B c (((univ:Finset (Fin 13)).erase x).erase b)).card=11 ∧
      hiddenOrder G/revealedOrder G<911/930+ε:=by
  obtain ⟨X,B,R,A,H⟩:=actual_repeated_near 11 4 ε he
  have L:loss 11 4=19/930:=by rw [loss_closed _ _ (by norm_num)];norm_num
  rw [L] at H
  refine ⟨X,B,R,A,?_⟩
  convert H using 1 <;> ring

#print axioms active_11_sharpness

theorem active_12_sharpness (ε:ℝ)(he:0<ε):
    ∃ (X:Law 2)(B:NNReal),
      let x:Fin 14:=0
      let b:Fin 14:=1
      let c:=repeatedSure b B
      let G:=oneRandomStages (stop X) c x
      0<revealedOrder G ∧
      (activeSet (stop X) B c (((univ:Finset (Fin 14)).erase x).erase b)).card=12 ∧
      hiddenOrder G/revealedOrder G<2129/2171+ε:=by
  obtain ⟨X,B,R,A,H⟩:=actual_repeated_near 12 4 ε he
  have L:loss 12 4=42/2171:=by rw [loss_closed _ _ (by norm_num)];norm_num
  rw [L] at H
  refine ⟨X,B,R,A,?_⟩
  convert H using 1 <;> ring

#print axioms active_12_sharpness

theorem active_13_sharpness (ε:ℝ)(he:0<ε):
    ∃ (X:Law 2)(B:NNReal),
      let x:Fin 15:=0
      let b:Fin 15:=1
      let c:=repeatedSure b B
      let G:=oneRandomStages (stop X) c x
      0<revealedOrder G ∧
      (activeSet (stop X) B c (((univ:Finset (Fin 15)).erase x).erase b)).card=13 ∧
      hiddenOrder G/revealedOrder G<1230/1253+ε:=by
  obtain ⟨X,B,R,A,H⟩:=actual_repeated_near 13 4 ε he
  have L:loss 13 4=23/1253:=by rw [loss_closed _ _ (by norm_num)];norm_num
  rw [L] at H
  refine ⟨X,B,R,A,?_⟩
  convert H using 1 <;> ring

#print axioms active_13_sharpness

theorem active_14_sharpness (ε:ℝ)(he:0<ε):
    ∃ (X:Law 2)(B:NNReal),
      let x:Fin 16:=0
      let b:Fin 16:=1
      let c:=repeatedSure b B
      let G:=oneRandomStages (stop X) c x
      0<revealedOrder G ∧
      (activeSet (stop X) B c (((univ:Finset (Fin 16)).erase x).erase b)).card=14 ∧
      hiddenOrder G/revealedOrder G<563/573+ε:=by
  obtain ⟨X,B,R,A,H⟩:=actual_repeated_near 14 4 ε he
  have L:loss 14 4=10/573:=by rw [loss_closed _ _ (by norm_num)];norm_num
  rw [L] at H
  refine ⟨X,B,R,A,?_⟩
  convert H using 1 <;> ring

#print axioms active_14_sharpness

theorem active_15_sharpness (ε:ℝ)(he:0<ε):
    ∃ (X:Law 2)(B:NNReal),
      let x:Fin 17:=0
      let b:Fin 17:=1
      let c:=repeatedSure b B
      let G:=oneRandomStages (stop X) c x
      0<revealedOrder G ∧
      (activeSet (stop X) B c (((univ:Finset (Fin 17)).erase x).erase b)).card=15 ∧
      hiddenOrder G/revealedOrder G<1597/1624+ε:=by
  obtain ⟨X,B,R,A,H⟩:=actual_repeated_near 15 4 ε he
  have L:loss 15 4=27/1624:=by rw [loss_closed _ _ (by norm_num)];norm_num
  rw [L] at H
  refine ⟨X,B,R,A,?_⟩
  convert H using 1 <;> ring

#print axioms active_15_sharpness

theorem active_16_sharpness (ε:ℝ)(he:0<ε):
    ∃ (X:Law 2)(B:NNReal),
      let x:Fin 18:=0
      let b:Fin 18:=1
      let c:=repeatedSure b B
      let G:=oneRandomStages (stop X) c x
      0<revealedOrder G ∧
      (activeSet (stop X) B c (((univ:Finset (Fin 18)).erase x).erase b)).card=16 ∧
      hiddenOrder G/revealedOrder G<3597/3655+ε:=by
  obtain ⟨X,B,R,A,H⟩:=actual_repeated_near 16 4 ε he
  have L:loss 16 4=58/3655:=by rw [loss_closed _ _ (by norm_num)];norm_num
  rw [L] at H
  refine ⟨X,B,R,A,?_⟩
  convert H using 1 <;> ring

#print axioms active_16_sharpness

theorem active_17_sharpness (ε:ℝ)(he:0<ε):
    ∃ (X:Law 2)(B:NNReal),
      let x:Fin 19:=0
      let b:Fin 19:=1
      let c:=repeatedSure b B
      let G:=oneRandomStages (stop X) c x
      0<revealedOrder G ∧
      (activeSet (stop X) B c (((univ:Finset (Fin 19)).erase x).erase b)).card=17 ∧
      hiddenOrder G/revealedOrder G<1622/1647+ε:=by
  obtain ⟨X,B,R,A,H⟩:=actual_repeated_near 17 5 ε he
  have L:loss 17 5=25/1647:=by rw [loss_closed _ _ (by norm_num)];norm_num
  rw [L] at H
  refine ⟨X,B,R,A,?_⟩
  convert H using 1 <;> ring

#print axioms active_17_sharpness

theorem active_18_sharpness (ε:ℝ)(he:0<ε):
    ∃ (X:Law 2)(B:NNReal),
      let x:Fin 20:=0
      let b:Fin 20:=1
      let c:=repeatedSure b B
      let G:=oneRandomStages (stop X) c x
      0<revealedOrder G ∧
      (activeSet (stop X) B c (((univ:Finset (Fin 20)).erase x).erase b)).card=18 ∧
      hiddenOrder G/revealedOrder G<5411/5491+ε:=by
  obtain ⟨X,B,R,A,H⟩:=actual_repeated_near 18 5 ε he
  have L:loss 18 5=80/5491:=by rw [loss_closed _ _ (by norm_num)];norm_num
  rw [L] at H
  refine ⟨X,B,R,A,?_⟩
  convert H using 1 <;> ring

#print axioms active_18_sharpness

theorem active_19_sharpness (ε:ℝ)(he:0<ε):
    ∃ (X:Law 2)(B:NNReal),
      let x:Fin 21:=0
      let b:Fin 21:=1
      let c:=repeatedSure b B
      let G:=oneRandomStages (stop X) c x
      0<revealedOrder G ∧
      (activeSet (stop X) B c (((univ:Finset (Fin 21)).erase x).erase b)).card=19 ∧
      hiddenOrder G/revealedOrder G<1197/1214+ε:=by
  obtain ⟨X,B,R,A,H⟩:=actual_repeated_near 19 5 ε he
  have L:loss 19 5=17/1214:=by rw [loss_closed _ _ (by norm_num)];norm_num
  rw [L] at H
  refine ⟨X,B,R,A,?_⟩
  convert H using 1 <;> ring

#print axioms active_19_sharpness

end
end HeterogeneousSure
end OrderValue
