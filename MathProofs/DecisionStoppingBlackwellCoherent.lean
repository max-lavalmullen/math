import MathProofs.DecisionStoppingBlackwellJoin
namespace DecisionStoppingBlackwell
noncomputable section
open Finset
universe u

def PairJoin {S A B C:Type u} [Fintype A] [Fintype B] [Fintype C]
    (P:S→A→ℝ) (Q:S→B→ℝ) (L:S→C→ℝ):Prop :=
  Dominates L P ∧ Dominates L Q ∧
    ∀ (T:Type u) [Fintype T] (H:S→T→ℝ), Dominates H P→Dominates H Q→Dominates H L

theorem join_joint_step {S A B C D:Type u} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (P:S→A→ℝ) (Q:S→B→ℝ) (L:S→C→ℝ) (H:S→D→ℝ)
    (J:PairJoin P Q L) (HP:Dominates H P) (PH:Dominates P H):
    ∃ K:S→D×B→ℝ,fstMarginal K=H ∧ sndMarginal K=Q ∧ Dominates L K ∧ Dominates K L:=by
  obtain ⟨K,FK,SK,LK⟩:=common_joint (dominates_trans J.1 PH) J.2.1
  have KH:=dominates_fst K
  have KQ:=dominates_snd K
  rw [FK] at KH
  rw [SK] at KQ
  exact ⟨K,FK,SK,LK,J.2.2 _ K (dominates_trans KH HP) KQ⟩

def History (A:ℕ→Type u):ℕ→Type u
  | 0 =>A 0
  | n+1 =>History A n × A (n+1)

instance histFintype (A:ℕ→Type u) [∀ n,Fintype (A n)] (n:ℕ):Fintype (History A n):=by
  induction n with
  |zero=>exact inferInstanceAs (Fintype (A 0))
  |succ n ih=>letI:Fintype (History A n):=ih;exact inferInstanceAs (Fintype (History A n×A (n+1)))

theorem coherent_prefix_joins {S:Type u} (A L:ℕ→Type u)
    [∀ n,Fintype (A n)] [∀ n,Fintype (L n)]
    (P:∀ n,S→A n→ℝ) (J:∀ n,S→L n→ℝ)
    (Z:Dominates (J 0) (P 0) ∧ Dominates (P 0) (J 0))
    (STEP:∀ n,PairJoin (J n) (P (n+1)) (J (n+1))):
    ∃ H:∀ n,S→History A n→ℝ,H 0=P 0 ∧
      (∀ n, fstMarginal (H (n+1))=H n ∧ sndMarginal (H (n+1))=P (n+1)) ∧
      (∀ n,Dominates (J n) (H n) ∧ Dominates (H n) (J n)):=by
  let Good (n:ℕ):= {H:S→History A n→ℝ // Dominates (J n) H ∧ Dominates H (J n)}
  let Z0:Good 0:=⟨P 0,Z⟩
  have step (n:ℕ) (prev:Good n):
      ∃ next:Good (n+1),fstMarginal next.val=prev.val ∧ sndMarginal next.val=P (n+1):=by
    obtain ⟨K,F,G,LK,KL⟩:=join_joint_step (J n) (P (n+1)) (J (n+1)) prev.val (STEP n) prev.property.2 prev.property.1
    exact ⟨⟨K,LK,KL⟩,F,G⟩
  let H:∀ n,Good n:=Nat.rec Z0 (fun n prev=>(step n prev).choose)
  refine ⟨fun n=>(H n).val,rfl,?_,fun n=>(H n).property⟩
  intro n
  exact (step n (H n)).choose_spec

/-- A common joint that is dominated by every other common joint is exactly a
Blackwell join. Minimality here is leastness, not merely undominatedness. -/
theorem joint_least_iff_join {S A B:Type u} [Fintype A] [Fintype B]
    (P:S→A→ℝ) (Q:S→B→ℝ) (J:S→A×B→ℝ)
    (F:fstMarginal J=P) (G:sndMarginal J=Q):
    PairJoin P Q J ↔ ∀ K:S→A×B→ℝ,fstMarginal K=P→sndMarginal K=Q→Dominates K J:=by
  have JP:=dominates_fst J
  have JQ:=dominates_snd J
  rw [F] at JP
  rw [G] at JQ
  constructor
  · intro H K FK GK
    have KP:=dominates_fst K
    have KQ:=dominates_snd K
    rw [FK] at KP
    rw [GK] at KQ
    exact H.2.2 _ K KP KQ
  · intro H
    refine ⟨JP,JQ,?_⟩
    intro T inst K KP KQ
    obtain ⟨M,FM,GM,KM⟩:=common_joint KP KQ
    exact dominates_trans KM (H M FM GM)

#print axioms coherent_prefix_joins
#print axioms joint_least_iff_join
end
end DecisionStoppingBlackwell
