import MathProofs.DecisionFeedbackUnified
import MathProofs.DecisionFeedbackOracle
namespace DecisionFeedback
open Finset
noncomputable section

theorem minMono_zero_iff (N L h:ℕ) (L0:0<L) :
    minMono N L h=0 ↔ N≤L*h := by
  let q:=N/L;let r:=N%L
  have D:L*q+r=N:=Nat.div_add_mod N L
  have RL:r<L:=Nat.mod_lt N L0
  change L*q.choose (h+1)+r*q.choose h=0 ↔ N≤L*h
  constructor
  · intro H
    have Q:q.choose (h+1)=0 := by
      have H0:L*q.choose (h+1)=0:=by omega
      exact (Nat.mul_eq_zero.mp H0).resolve_left L0.ne'
    have QL:q≤h:=by have:=Nat.choose_eq_zero_iff.mp Q;omega
    rcases lt_or_eq_of_le QL with qh|qh
    · have U:=Nat.mul_le_mul_left L (show q+1≤h by omega)
      rw [Nat.mul_succ] at U
      omega
    · rw [qh] at H D
      have HP : 0<h.choose h:=Nat.choose_pos le_rfl
      have R0:r*h.choose h=0:=by omega
      have E:r=0:=(Nat.mul_eq_zero.mp R0).resolve_right HP.ne'
      rw [E,add_zero] at D
      exact D.symm.le
  · intro H
    have Q:q≤h := by
      by_contra QH
      have U:=Nat.mul_le_mul_left L (show h+1≤q by omega)
      rw [Nat.mul_succ] at U
      omega
    have QZ:q.choose (h+1)=0:=Nat.choose_eq_zero_of_lt (by omega)
    rw [QZ,mul_zero,zero_add]
    rcases lt_or_eq_of_le Q with Q|Q
    · rw [Nat.choose_eq_zero_of_lt Q,mul_zero]
    · rw [Q] at D
      have R:r=0:=by omega
      rw [R,zero_mul]

theorem sharp_binary_saturation {X B M:Type} [Fintype X] [DecidableEq X] [Nonempty X]
    [Fintype B] [DecidableEq B] [Nonempty B] [Fintype M] [DecidableEq M] [Nonempty M]
    (h:ℕ) (H0:0<h) (K:h+1≤Fintype.card X) (M2:Fintype.card M=2) :
    generalValue (X:=X) (B:=B) (M:=M) (h+1)=
      (min (h+1) (Fintype.card M):ℝ)/(h+1) ↔
        Fintype.card X≤2^(Fintype.card B)*h := by
  rw [general_value_closed h K (Or.inr (by omega))]
  unfold exactValue
  rw [M2]
  change _ = min ((h:ℝ)+1) 2 / ((h:ℝ)+1) ↔ _
  rw [min_eq_right (show (2:ℝ)≤(h:ℝ)+1 by exact_mod_cast (show 2≤h+1 by omega))]
  have C : 0<((Fintype.card X).choose (h+1):ℝ):=by exact_mod_cast Nat.choose_pos K
  have D : (0:ℝ)<(h:ℝ)+1:=by positivity
  have E : (Fintype.card (B→M))=2^Fintype.card B:=by rw [Fintype.card_fun,M2]
  push_cast
  rw [E,←minMono_zero_iff (Fintype.card X) (2^Fintype.card B) h (by positivity)]
  constructor
  · intro H
    have Q:= (div_eq_div_iff (mul_pos C D).ne' D.ne').mp H
    have Z : (minMono (Fintype.card X) (2^Fintype.card B) h:ℝ)=0 := by nlinarith
    exact_mod_cast Z
  · intro H
    rw [H,Nat.cast_zero,sub_zero]
    field_simp [C.ne',D.ne']
    <;> ring

theorem pair_label_injective {X B M:Type} [Fintype X] [DecidableEq X] [Nonempty X]
    [Fintype B] [DecidableEq B] [Nonempty B] [Fintype M] [DecidableEq M] [Nonempty M]
    (e:B→X→M) :
    (∀ H:Finset X,H.card=2→∃ b:B,Set.InjOn (e b) ↑H) ↔ Function.Injective (label e) := by
  classical
  constructor
  · intro H x y he
    by_contra hn
    obtain ⟨b,hb⟩:=H {x,y} (card_pair hn)
    exact hn (hb (by simp) (by simp) (congrFun he b))
  · intro I H HH
    obtain ⟨x,y,hne,rfl⟩:=card_eq_two.mp HH
    have ne : label e x≠label e y:=fun h=>hne (I h)
    have ex : ∃ b:B,e b x≠e b y := by
      by_contra N;push_neg at N
      apply ne;funext b;exact N b
    obtain ⟨b,hb⟩:=ex
    refine ⟨b,?_⟩
    intro u hu v hv E
    simp only [coe_insert,coe_singleton,Set.mem_insert_iff,Set.mem_singleton_iff] at hu hv
    rcases hu with rfl|rfl <;> rcases hv with rfl|rfl
    · rfl
    · exact False.elim (hb E)
    · exact False.elim (hb E.symm)
    · rfl

theorem pair_full_feedback_threshold {X B M:Type} [Fintype X] [DecidableEq X] [Nonempty X]
    [Fintype B] [DecidableEq B] [Nonempty B] [Fintype M] [DecidableEq M] [Nonempty M]
    (N:2≤Fintype.card X) :
    generalValue (X:=X) (B:=B) (M:=M) 2=1 ↔ Fintype.card X≤(Fintype.card M)^Fintype.card B := by
  rw [value_one_iff_perfect_family 2 (by omega) N]
  simp_rw [pair_label_injective]
  rw [←Fintype.card_fun (α:=B) (β:=M)]
  constructor
  · rintro ⟨e,h⟩
    exact Fintype.card_le_of_injective (label e) h
  · intro H
    let C : X→(B→M):=fun x=>(Fintype.equivFin (B→M)).symm (Fin.castLE H (Fintype.equivFin X x))
    let e : B→X→M:=fun b x=>C x b
    refine ⟨e,?_⟩
    intro x y h
    apply (Fintype.equivFin X).injective
    apply Fin.ext
    have z:Fin.castLE H (Fintype.equivFin X x)=Fin.castLE H (Fintype.equivFin X y):=
      (Fintype.equivFin (B→M)).symm.injective h
    exact congrArg (fun a:Fin (Fintype.card (B→M))=>a.val) z

#print axioms minMono_zero_iff
#print axioms sharp_binary_saturation
#print axioms pair_full_feedback_threshold
end
end DecisionFeedback
