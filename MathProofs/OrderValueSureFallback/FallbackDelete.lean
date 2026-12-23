import MathProofs.OrderValueSureFallback.FallbackHidden
namespace Fallback
open OrderValue ManySure Finset
noncomputable section

def baseHidden {n : ℕ} (F : Fin n→ℝ→ℝ) (S : Finset (Fin n)) :=
  hiddenSeeded F 1 S.card S

theorem baseHidden_ge {n : ℕ} (F : Fin n→ℝ→ℝ) (hF : ∀ i t,1≤t→1≤F i t)
    (S : Finset (Fin n)) : 1≤baseHidden F S := seeded_hidden_ge F hF S.card S rfl

theorem baseHidden_mul {n : ℕ} (F : Fin n→ℝ→ℝ) (S : Finset (Fin n)) :
    baseHidden F S*(S.card:ℝ)=∑ i∈S,F i (baseHidden F (S.erase i)) := by
  by_cases H:S.Nonempty
  · have c:=card_pos.mpr H
    obtain ⟨k,hk⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt c)
    have E : ∀ i∈S, (S.erase i).card=k := by intro i hi;rw [card_erase_of_mem hi,hk];omega
    unfold baseHidden
    rw [hk,hiddenSeeded,hk]
    have K : (↑(k+1):ℝ)≠0:=by positivity
    rw [div_mul_cancel₀ _ K]
    exact sum_congr rfl fun i hi=>by rw [E i hi]
  · have H:=not_nonempty_iff_eq_empty.mp H
    subst S;simp [baseHidden]

theorem baseHidden_delete {n : ℕ} (F : Fin n→ℝ→ℝ) (hF : ∀ i t,1≤t→1≤F i t)
    (p : Fin n→Prop) [DecidablePred p] (sureF : ∀ i,¬p i→F i=sure)
    (k : ℕ) (S : Finset (Fin n)) (hc:S.card=k) :
    baseHidden F S=baseHidden F (S.filter p) := by
  classical
  induction k generalizing S with
  | zero=>have h:=card_eq_zero.mp hc;subst S;simp
  | succ k ih=>
    let T:=S.filter p
    have H := baseHidden_mul F S
    have K := baseHidden_mul F T
    have J : ∀ i∈S, baseHidden F (S.erase i)=baseHidden F (T.erase i) := by
      intro i hi
      rw [ih (S.erase i) (by rw [card_erase_of_mem hi,hc];omega),filter_erase]
    have R : ∀ i∈S.filter (fun i=>¬p i), F i (baseHidden F (T.erase i))=baseHidden F T := by
      intro i hi
      have h := (mem_filter.mp hi).2
      have no : i∉T:=by simp [T,h]
      rw [sureF i h,erase_eq_of_notMem no]
      unfold sure
      exact max_eq_right (baseHidden_ge F hF T)
    have eq : (∑ i∈S,F i (baseHidden F (S.erase i)))=
        (∑ i∈T,F i (baseHidden F (T.erase i)))+
        ((S.filter (fun i=>¬p i)).card:ℝ)*baseHidden F T := by
      rw [sum_congr rfl (fun i hi=>congrArg (F i) (J i hi)),
        ←sum_filter_add_sum_filter_not S p, sum_congr rfl R,sum_const,nsmul_eq_mul]
    rw [eq,←K] at H
    have C := filter_card_add_filter_neg_card_eq_card (s:=S) p
    have C' : (T.card:ℝ)+((S.filter (fun i=>¬p i)).card:ℝ)=(S.card:ℝ):=by exact_mod_cast C
    have hp : (S.card:ℝ)≠0:=by rw [hc];positivity
    apply mul_right_cancel₀ hp
    calc
      _ = baseHidden F T*(T.card:ℝ)+((S.filter (fun i=>¬p i)).card:ℝ)*baseHidden F T := H
      _ = _ := by rw [←C'];ring

theorem hidden_uniform_bound {n : ℕ} (F : Fin n→ℝ→ℝ) (hF : stageOK F)
    (hge : ∀ i t,1≤t→1≤F i t)
    (p : Fin n→Prop) [DecidablePred p] (sureF : ∀ i,¬p i→F i=sure)
    (S : Finset (Fin n)) (hS:S.Nonempty) :
    0≤baseHidden F (S.filter p)-hiddenStage F S.card S ∧
    baseHidden F (S.filter p)-hiddenStage F S.card S≤((S.filter p).card:ℝ)/(S.card:ℝ) := by
  rw [←baseHidden_delete F hge p sureF S.card S rfl,←hidden_zero F]
  obtain ⟨k,hk⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (card_pos.mpr hS))
  unfold baseHidden
  rw [hk]
  have J:=hidden_fallback_bound F hF p sureF k S hk
  rw [hk] at J
  exact J

#print axioms baseHidden_delete
#print axioms hidden_uniform_bound
end
end Fallback
