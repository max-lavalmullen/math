import MathProofs.DecisionDispatchHermiteNodeCount
import MathProofs.DecisionDispatchRectangularPerturbation
import MathProofs.DecisionDispatchGeneralResidualTarget
namespace DecisionDispatch
open Finset Filter Topology
noncomputable section
variable {I:Type} [Fintype I] [DecidableEq I]
theorem mixed_spanning_subset (s:ℕ) (hs:0<s):
    ∃ e:Fin (s+1)↪ (Fin s ⊕ Fin (s+1)),Function.Injective (mixedNode s ∘ e):=by
  classical
  let S:=univ.image (mixedNode s)
  let f:(Fin s ⊕ Fin (s+1))→↥S:=fun i=>⟨mixedNode s i,mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩
  have fs:Function.Surjective f:=by
    intro y
    obtain ⟨i,_,hi⟩:=mem_image.mp y.property
    exact ⟨i,Subtype.ext hi⟩
  have C:s+1≤Fintype.card ↥S:=by rw [Fintype.card_coe];exact mixed_distinct_nodes s hs
  let g:Fin (s+1)→↥S:=fun i=>(Fintype.equivFin ↥S).symm (Fin.castLE C i)
  have gi:Function.Injective g:=by
    intro a b h
    apply Fin.ext
    exact congrArg (fun x:Fin (Fintype.card ↥S)=>(x:ℕ)) ((Fintype.equivFin ↥S).symm.injective h)
  let e:Fin (s+1)↪ (Fin s ⊕ Fin (s+1)):=⟨Function.surjInv fs ∘ g,(Function.injective_surjInv fs).comp gi⟩
  refine ⟨e,?_⟩
  intro a b h
  apply gi
  have A(i:Fin (s+1)):f (e i)=g i:=Function.surjInv_eq fs (g i)
  rw [←A a,←A b]
  apply Subtype.ext
  exact h
/-- Exact residual moments on parity-rounded O(sqrt n) nodes, uniformly
for all sufficiently large dimensions and arbitrary strictly positive
subcritical tail budgets. -/
theorem general_residual_law (s:ℕ) (hs:0<s) (w θ:I→ℝ)
    (hθ:∀ i,0≤θ i) (hθ1:∀ i,θ i≤1)
    (hb:0<∑ i,w i*(θ i)^(2*s)) (hb1:∑ i,w i*(θ i)^(2*s)<(s.factorial:ℝ)):
    ∃ v:ℕ→(Fin s ⊕ Fin (s+1))→ℝ,
    ∀ᶠ n:ℕ in atTop,(∀ i,0<v n i)∧
      (∀ j:Fin (s+1),∑ i,v n i*((residualNode (mixedNode s i) n)^2/(n:ℝ))^(j:ℕ)=
        generalResidualTarget s (j:ℕ) w θ n):=by
  let b:=∑ i,w i*(θ i)^(2*s)
  obtain ⟨e,ei⟩:=mixed_spanning_subset s hs
  let x(n:ℕ)(i:Fin s ⊕ Fin (s+1)):ℝ:=(residualNode (mixedNode s i) n)^2/(n:ℝ)
  let q(n:ℕ)(j:Fin (s+1)):ℝ:=generalResidualTarget s (j:ℕ) w θ n
  let q0(j:Fin (s+1)):ℝ:=(hermiteWalk (s+1) (2*(j:ℕ)) 0:ℝ)-(if (j:ℕ)=s then b else 0)
  obtain ⟨v,_,T⟩:=positive_spanning_moment_perturbation e x (mixedNode s) q q0 (mixedWeight s hs b)
    (fun i=>residual_round_limit _ (mixed_node_nonneg s i)) ei
    (fun j=>general_residual_target_limit s (j:ℕ) hs (by omega) w θ hθ hθ1)
    (mixed_weight_pos s hs b hb hb1) (fun j=>mixed_squared_moments s hs b (j:ℕ) (by omega))
  exact ⟨v,T⟩
#print axioms mixed_spanning_subset
#print axioms general_residual_law
end
end DecisionDispatch
