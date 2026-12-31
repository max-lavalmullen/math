import MathProofs.DecisionFeedbackCoverage
import MathProofs.DecisionFeedbackRandomRows
namespace DecisionFeedback
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [DecidableEq X] [Nonempty X]
  [Fintype Y] [DecidableEq Y] [Nonempty Y]

def uniformRow : X→Y→ℝ:=fun _ _=>1/(Fintype.card Y:ℝ)

theorem uniformRow_sum (x:X) : (∑ y:Y,uniformRow x y)=1 := by
  unfold uniformRow
  simp only [sum_const,card_univ,nsmul_eq_mul]
  have H:0<(Fintype.card Y:ℝ):=by exact_mod_cast Fintype.card_pos
  field_simp [H.ne']

theorem uniformRow_nonneg (x:X) (y:Y) : 0≤uniformRow x y := by unfold uniformRow;positivity

theorem all_same_probability (H:Finset X) (y:Y) :
    (∑ c:X→Y,if H⊆fiber c y then tableWeight (uniformRow (X:=X) (Y:=Y)) c else 0)=
      (1/(Fintype.card Y:ℝ))^H.card := by
  classical
  let K:X→Y→ℝ:=fun x a=>if x∈H ∧ a≠y then 0 else uniformRow x a
  have E (c:X→Y) : (if H⊆fiber c y then tableWeight (uniformRow (X:=X) (Y:=Y)) c else 0)=
      tableWeight K c := by
    by_cases h:H⊆fiber c y
    · rw [if_pos h]
      unfold tableWeight
      apply prod_congr rfl
      intro x _
      unfold K
      rw [if_neg]
      exact fun z=>z.2 ((subset_fiber_iff c H y).1 h x z.1)
    · rw [if_neg h]
      have ex : ∃ x∈H,c x≠y := by
        by_contra N
        push_neg at N
        exact h ((subset_fiber_iff c H y).2 N)
      obtain ⟨x,hx,Hx⟩:=ex
      unfold tableWeight
      symm
      exact prod_eq_zero (mem_univ x) (by simp [K,hx,Hx])
  simp_rw [E]
  rw [table_weight_sum_general]
  have S (x:X) : (∑ a:Y,K x a)=if x∈H then 1/(Fintype.card Y:ℝ) else 1 := by
    by_cases hx:x∈H
    · rw [if_pos hx]
      rw [sum_eq_single y]
      · simp [K,hx,uniformRow]
      · intro b _ hb;simp [K,hx,hb]
      · simp
    · simp [K,hx,uniformRow_sum]
  simp_rw [S]
  rw [prod_ite,prod_const,prod_const_one,mul_one,filter_mem_eq_inter,univ_inter]

theorem mono_hash_expect (H:Finset X) (HN:H.Nonempty) :
    (∑ c:X→Y,tableWeight (uniformRow (X:=X) (Y:=Y)) c*(mono c H:ℝ))=
      (Fintype.card Y:ℝ)*(1/(Fintype.card Y:ℝ))^H.card := by
  classical
  simp_rw [mono_indicator _ H HN,Nat.cast_sum,mul_sum]
  rw [sum_comm]
  have E (y:Y) : (∑ c:X→Y,tableWeight (uniformRow (X:=X) (Y:=Y)) c*
      ((if H⊆fiber c y then 1 else 0:ℕ):ℝ))=
        (1/(Fintype.card Y:ℝ))^H.card := by
    rw [←all_same_probability H y]
    apply sum_congr rfl;intro c _
    split_ifs <;> simp
  simp_rw [E,sum_const,card_univ,nsmul_eq_mul]

theorem minMono_hash_bound (h:ℕ) :
    (minMono (Fintype.card X) (Fintype.card Y) h:ℝ)≤
      ((Fintype.card X).choose (h+1):ℝ)*(Fintype.card Y:ℝ)*(1/(Fintype.card Y:ℝ))^(h+1) := by
  classical
  let U : X→Y→ℝ:=uniformRow
  have W (c:X→Y): 0≤tableWeight U c := table_weight_nonneg U uniformRow_nonneg c
  have S : (∑ c:X→Y,tableWeight U c)=1 := table_weight_sum U uniformRow_sum
  calc
    _ = ∑ c:X→Y,tableWeight U c*(minMono (Fintype.card X) (Fintype.card Y) h:ℝ) := by rw [←sum_mul,S,one_mul]
    _ ≤ ∑ c:X→Y,tableWeight U c*(∑ j:Context X (h+1),(mono c j.val:ℝ)) := by
      apply sum_le_sum;intro c _
      apply mul_le_mul_of_nonneg_left _ (W c)
      have Z:=min_choose_sum c h
      rw [←mono_sum c (h+1) (by omega)] at Z
      exact_mod_cast Z
    _ = _ := by
      simp_rw [mul_sum]
      rw [sum_comm]
      have E (j:Context X (h+1)) : (∑ c:X→Y,tableWeight U c*(mono c j.val:ℝ))=
          (Fintype.card Y:ℝ)*(1/(Fintype.card Y:ℝ))^(h+1) := by
        rw [mono_hash_expect j.val (card_pos.mp (by rw [j.prop];omega)),j.prop]
      simp_rw [E,sum_const,card_univ,context_card,nsmul_eq_mul]
      ring

theorem finite_hash_guarantee {B M:Type} [Fintype B] [DecidableEq B] [Nonempty B]
    [Fintype M] [DecidableEq M] [Nonempty M] (h:ℕ) (K:h+1≤Fintype.card X) :
    (2-(Fintype.card (B→M):ℝ)*(1/(Fintype.card (B→M):ℝ))^(h+1))/(h+1)≤
      exactValue (Fintype.card X) (Fintype.card (B→M)) h := by
  have H:=minMono_hash_bound (X:=X) (Y:=B→M) h
  unfold exactValue
  have C:0<((Fintype.card X).choose (h+1):ℝ):=by exact_mod_cast Nat.choose_pos K
  have D:0<((h:ℝ)+1):=by positivity
  apply (le_div_iff₀ (mul_pos C D)).2
  calc
    _ = 2*((Fintype.card X).choose (h+1):ℝ)-
       ((Fintype.card X).choose (h+1):ℝ)*(Fintype.card (B→M):ℝ)*(1/(Fintype.card (B→M):ℝ))^(h+1) := by
      field_simp [D.ne']
      ring
    _ ≤ _ := by linarith

#print axioms all_same_probability
#print axioms mono_hash_expect
#print axioms minMono_hash_bound
#print axioms finite_hash_guarantee
end
end DecisionFeedback
