import MathProofs.OrderValueHeterogeneousSure.Algebra
namespace OrderValue
namespace HeterogeneousSure
open Finset
noncomputable section

/-- Exact averaging over all permutations, allowing a terminal test of
the order-specific continuation value. -/
def revTest {n:ℕ}(G:Fin n→ℝ→ℝ)(g:ℝ→ℝ)(S:Finset (Fin n)):ℝ:=
  ((S.toList.permutations.map (fun L=>g (revealedStage G L))).sum)/(S.card.factorial:ℝ)

def hidSet {n:ℕ}(G:Fin n→ℝ→ℝ)(S:Finset (Fin n)):ℝ:=hiddenStage G S.card S

theorem revTest_congr {n:ℕ}(G:Fin n→ℝ→ℝ)(g h:ℝ→ℝ)(S:Finset (Fin n))
    (eq:∀ L∈S.toList.permutations,g (revealedStage G L)=h (revealedStage G L)):
    revTest G g S=revTest G h S:=by
  unfold revTest
  rw [List.map_congr_left eq]

theorem revTest_const {n:ℕ}(G:Fin n→ℝ→ℝ)(z:ℝ)(S:Finset (Fin n)):
    revTest G (fun _=>z) S=z:=by
  unfold revTest
  have p:(S.card.factorial:ℝ)≠0:=by positivity
  field_simp
  simp [List.length_permutations,Finset.length_toList,mul_comm]

theorem revTest_head {n:ℕ}(G:Fin n→ℝ→ℝ)(g:ℝ→ℝ)(S:Finset (Fin n))(hne:S.Nonempty):
    (S.card:ℝ)*revTest G g S=∑ i∈S,revTest G (fun t=>g (G i t)) (S.erase i):=by
  unfold revTest
  have E:(S.toList.permutations.map (fun L=>g (revealedStage G L))).sum=
      ∑ i∈S,(((S.erase i).toList.permutations).map (fun L=>g (G i (revealedStage G L)))).sum:=by
    rw [←((headLists_perm S hne).map (fun L=>g (revealedStage G L))).sum_eq]
    unfold headLists
    rw [List.map_flatMap,list_sum_flatMap']
    simp only [List.map_map,Function.comp_def,revealedStage,Finset.sum_map_toList]
  rw [E]
  have C:0<S.card:=card_pos.mpr hne
  have cf:(S.card:ℝ)≠0:=by positivity
  have D:(S.card.factorial:ℝ)=(S.card:ℝ)*((S.card-1).factorial:ℝ):=by
    exact_mod_cast (show S.card.factorial=S.card*(S.card-1).factorial from by
      conv_lhs=>rw [show S.card=(S.card-1)+1 by omega,Nat.factorial_succ]
      rw [show (S.card-1)+1=S.card by omega])
  rw [D]
  have R:(∑ i∈S, (List.map (fun L=>g (G i (revealedStage G L))) (S.erase i).toList.permutations).sum /
         ((S.erase i).card.factorial:ℝ))=
        (∑ i∈S,(List.map (fun L=>g (G i (revealedStage G L))) (S.erase i).toList.permutations).sum) /
          ((S.card-1).factorial:ℝ):=by
    rw [Finset.sum_div]
    apply sum_congr rfl
    intro i hi
    rw [card_erase_of_mem hi]
  rw [R]
  field_simp <;> ring

theorem hidSet_head {n:ℕ}(G:Fin n→ℝ→ℝ)(S:Finset (Fin n))(hne:S.Nonempty):
    (S.card:ℝ)*hidSet G S=∑ i∈S,G i (hidSet G (S.erase i)):=by
  have C:0<S.card:=card_pos.mpr hne
  have E:S.card=(S.card-1)+1:=by omega
  have H:hidSet G S=(∑ i∈S,G i (hiddenStage G (S.card-1) (S.erase i)))/(S.card:ℝ):=by
    unfold hidSet
    conv_lhs=>rw [E,hiddenStage]
  rw [H]
  have Q:(∑ i∈S,G i (hidSet G (S.erase i)))=∑ i∈S,G i (hiddenStage G (S.card-1) (S.erase i)):=by
    apply sum_congr rfl
    intro i hi
    rw [hidSet,card_erase_of_mem hi]
  rw [Q]
  field_simp

theorem hidSet_empty {n:ℕ}(G:Fin n→ℝ→ℝ):hidSet G ∅=0:=by simp [hidSet,hiddenStage]

#print axioms revTest_head
#print axioms hidSet_head
end
end HeterogeneousSure
end OrderValue
