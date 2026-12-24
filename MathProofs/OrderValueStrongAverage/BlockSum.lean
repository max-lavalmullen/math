import MathProofs.OrderValueStrongAverage.BlockRecurrences
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section
variable {α:Type*}[DecidableEq α]

def cellWeight (u v a b:ℕ):ℚ:=
  if a+b=0 then 0 else
    (Nat.fast_choose u a:ℚ)*(Nat.fast_choose v b:ℚ)/(Nat.fast_choose (u+v) (a+b):ℚ)

theorem weight_nonneg (u v a b:ℕ):0≤cellWeight u v a b:=by
  unfold cellWeight
  split <;> positivity

theorem pairAvg_raw (A C:Finset α)(a b:ℕ)(f:Finset α→Finset α→ℝ):
    ((A.card.choose a:ℝ)*(C.card.choose b:ℝ))*pairAvg A C a b f=
      ∑ S∈A.powersetCard a,∑ T∈C.powersetCard b,f S T:=by
  by_cases ha:a≤A.card
  · by_cases hb:b≤C.card
    · have h1:0<(A.card.choose a:ℝ):=by exact_mod_cast Nat.choose_pos ha
      have h2:0<(C.card.choose b:ℝ):=by exact_mod_cast Nat.choose_pos hb
      unfold pairAvg subsetAvg
      rw [←sum_div]
      field_simp <;> ring
    · have E:C.powersetCard b=∅:=powersetCard_eq_empty.mpr (by omega)
      simp [pairAvg,subsetAvg,E,Nat.choose_eq_zero_of_lt (by omega : C.card<b)]
  · have E:A.powersetCard a=∅:=powersetCard_eq_empty.mpr (by omega)
    simp [pairAvg,subsetAvg,E,Nat.choose_eq_zero_of_lt (by omega : A.card<a)]

theorem subsetAvg_block (A C:Finset α)(dj:Disjoint A C)(r:ℕ)(rp:0<r)
    (f:Finset α→ℝ):
    subsetAvg (A∪C) r f=
      ∑ a∈range (r+1),(cellWeight A.card C.card a (r-a):ℝ)*
        pairAvg A C a (r-a) (fun S T=>f (S∪T)):=by
  unfold subsetAvg
  rw [sum_split_card A C dj r f,card_union_of_disjoint dj,sum_div]
  apply sum_congr rfl
  intro a ha
  have ar:a≤r:=by have M:=mem_range.mp ha;omega
  have rt:a+(r-a)=r:=by omega
  rw [←pairAvg_raw A C a (r-a) (fun S T=>f (S∪T))]
  simp only [cellWeight,rt,if_neg (Nat.ne_of_gt rp),Rat.cast_div,Rat.cast_mul,Rat.cast_natCast,←Nat.choose_eq_fast_choose]
  ring

/-- Finite diagonal-to-rectangular reindexing. Out-of-range binomial cells
are zero, so the valid set is a rectangle minus the origin. -/
theorem sum_diag_to_rect (u v:ℕ)(f:ℕ→ℕ→ℝ)
    (outside:∀ a b, u<a ∨ v<b → f a b=0)(zero:f 0 0=0):
    (∑ r∈range (u+v),∑ a∈range (r+2),f a (r+1-a))=
      ∑ a∈range (u+1),∑ b∈range (v+1),f a b:=by
  classical
  let L:Finset (Σ _ : ℕ, ℕ):=(range (u+v)).sigma (fun r=>range (r+2))
  let R:Finset (ℕ×ℕ):=(range (u+1)) ×ˢ (range (v+1))
  let P:Finset (Σ _ : ℕ, ℕ):=L.filter (fun p=>p.2≤u ∧ p.1+1-p.2≤v)
  let Q:Finset (ℕ×ℕ):=R.filter (fun p=>p.1+p.2≠0)
  have Lsum:(∑ p∈L,f p.2 (p.1+1-p.2))=∑ r∈range (u+v),∑ a∈range (r+2),f a (r+1-a):=by
    unfold L
    rw [sum_sigma]
  have Rsum:(∑ p∈R,f p.1 p.2)=∑ a∈range (u+1),∑ b∈range (v+1),f a b:=by
    unfold R
    rw [sum_product]
  rw [←Lsum,←Rsum]
  have hL:(∑ p∈P,f p.2 (p.1+1-p.2))=∑ p∈L,f p.2 (p.1+1-p.2):=by
    unfold P
    apply sum_filter_of_ne
    intro p hp hval
    by_contra! h
    exact hval (outside _ _ (by omega))
  have hR:(∑ p∈Q,f p.1 p.2)=∑ p∈R,f p.1 p.2:=by
    unfold Q
    apply sum_filter_of_ne
    intro p hp hn
    by_contra! H
    have e1:p.1=0:=by omega
    have e2:p.2=0:=by omega
    exact hn (by rw [e1,e2,zero])
  rw [←hL,←hR]
  refine sum_bij' (fun p _=>(p.2,p.1+1-p.2)) (fun p _=>⟨p.1+p.2-1,p.1⟩) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨hl,ha,hb⟩:=mem_filter.mp hp
    have ⟨hr,ht⟩:=mem_sigma.mp hl
    have H:=mem_range.mp hr
    have K:=mem_range.mp ht
    change (p.2,p.1+1-p.2)∈Q
    apply mem_filter.mpr
    exact ⟨mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩,by omega⟩
  · intro p hp
    obtain ⟨hr,hpos⟩:=mem_filter.mp hp
    obtain ⟨ha,hb⟩:=mem_product.mp hr
    have A:=mem_range.mp ha
    have B:=mem_range.mp hb
    change (⟨p.1+p.2-1,p.1⟩ : Σ _ : ℕ, ℕ)∈P
    apply mem_filter.mpr
    refine ⟨mem_sigma.mpr ⟨?_,?_⟩,?_,?_⟩
    · change p.1+p.2-1∈range (u+v);exact mem_range.mpr (by omega)
    · change p.1∈range (p.1+p.2-1+2);exact mem_range.mpr (by omega)
    · change p.1≤u;omega
    · change p.1+p.2-1+1-p.1≤v;omega
  · intro p hp
    obtain ⟨hl,ha,hb⟩:=mem_filter.mp hp
    have ⟨hr,ht⟩:=mem_sigma.mp hl
    have K:=mem_range.mp ht
    obtain ⟨r,a⟩:=p
    simp only at *
    congr <;> omega
  · intro p hp
    have H: p.1+p.2≠0:=(mem_filter.mp hp).2
    obtain ⟨a,b⟩:=p
    simp only at *
    congr <;> omega
  · intros;rfl

theorem sum_all_blockAvg (A C:Finset α)(dj:Disjoint A C)(f:Finset α→ℝ):
    (∑ r∈range (A.card+C.card),subsetAvg (A∪C) (r+1) f)=
      ∑ a∈range (A.card+1),∑ b∈range (C.card+1),
        (cellWeight A.card C.card a b:ℝ)*pairAvg A C a b (fun S T=>f (S∪T)):=by
  have eq:(∑ r∈range (A.card+C.card),subsetAvg (A∪C) (r+1) f)=
      ∑ r∈range (A.card+C.card),∑ a∈range (r+2),(cellWeight A.card C.card a (r+1-a):ℝ)*pairAvg A C a (r+1-a) (fun S T=>f (S∪T)):=by
    apply sum_congr rfl
    intro r hr
    exact subsetAvg_block A C dj (r+1) (by omega) f
  rw [eq]
  apply sum_diag_to_rect A.card C.card (fun a b=>(cellWeight A.card C.card a b:ℝ)*pairAvg A C a b (fun S T=>f (S∪T)))
  · intro a b h
    rcases h with ha|hb
    · simp [cellWeight,←Nat.choose_eq_fast_choose,Nat.choose_eq_zero_of_lt ha]
    · simp [cellWeight,←Nat.choose_eq_fast_choose,Nat.choose_eq_zero_of_lt hb]
  · simp [cellWeight]

#print axioms sum_all_blockAvg
end
end StrongAverage
end HeterogeneousSure
end OrderValue
