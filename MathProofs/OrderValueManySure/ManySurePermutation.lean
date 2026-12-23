import MathProofs.OrderValueManySure.ManySureRevealedModel
namespace ManySure
open Finset
open scoped BigOperators
noncomputable section

def ps {α : Type*} [DecidableEq α] (S : Finset α) : Finset (List α) :=
  S.toList.permutations.toFinset

theorem mem_ps {α : Type*} [DecidableEq α] (S : Finset α) (L : List α) :
    L∈ps S ↔ L.Nodup ∧ ∀ i,i∈L↔i∈S := by
  unfold ps
  rw [List.mem_toFinset,List.mem_permutations]
  constructor
  · intro h
    exact ⟨h.nodup_iff.2 S.nodup_toList,fun i=>by rw [h.mem_iff,mem_toList]⟩
  · rintro ⟨hn,hm⟩
    exact (List.perm_ext_iff_of_nodup hn S.nodup_toList).2 (fun i=>by rw [mem_toList]; exact hm i)

theorem ps_card {α : Type*} [DecidableEq α] (S : Finset α) : (ps S).card=S.card.factorial := by
  unfold ps
  rw [List.toFinset_card_of_nodup (List.nodup_permutations _ S.nodup_toList),List.length_permutations,length_toList]

theorem ps_reverse {α : Type*} [DecidableEq α] (S : Finset α) (L : List α) :
    L.reverse∈ps S↔L∈ps S := by
  rw [mem_ps,mem_ps]
  simp

theorem ps_append_last {α : Type*} [DecidableEq α] (S : Finset α) (i : α) (L : List α) :
    L++[i]∈ps S ↔ i∈S ∧ L∈ps (S.erase i) := by
  rw [mem_ps,mem_ps,List.nodup_append']
  simp only [List.nodup_singleton,true_and,List.mem_append,List.mem_singleton,
    mem_erase]
  constructor
  · rintro ⟨⟨hN,hni⟩,hM⟩
    refine ⟨(hM i).1 (Or.inr rfl),hN,fun j=>?_⟩
    constructor
    · intro hj
      exact ⟨fun e=>hni (e ▸ hj) (by simp),(hM j).1 (Or.inl hj)⟩
    · rintro ⟨hne,hj⟩
      exact ((hM j).2 hj).resolve_right hne
  · rintro ⟨hi,hN,hM⟩
    refine ⟨⟨hN,fun j hj hji=>by have E : j=i := List.mem_singleton.1 hji; subst j; exact ((hM i).1 hj).1 rfl⟩,fun j=>?_⟩
    constructor
    · rintro (hj|rfl)
      · exact ((hM j).1 hj).2
      · exact hi
    · intro hj
      by_cases h : j=i
      · exact Or.inr h
      · exact Or.inl ((hM j).2 ⟨h,hj⟩)

theorem last_partition {α : Type*} [DecidableEq α] (S : Finset α) (hS : S.Nonempty) :
    ps S=S.biUnion (fun i=>(ps (S.erase i)).image (fun L=>L++[i])) := by
  ext L
  induction L using List.reverseRecOn with
  | nil =>
    constructor
    · intro H
      obtain ⟨i,hi⟩ := hS
      exact False.elim (by simpa using ((mem_ps S []).1 H).2 i |>.2 hi)
    · intro h
      obtain ⟨i,hi,h⟩ := mem_biUnion.1 h
      obtain ⟨M,hM,e⟩ := mem_image.1 h
      simp at e
  | append_singleton L i ih =>
    rw [ps_append_last]
    constructor
    · rintro ⟨hi,hL⟩
      exact mem_biUnion.2 ⟨i,hi,mem_image.2 ⟨L,hL,rfl⟩⟩
    · intro h
      obtain ⟨j,hj,h⟩:=mem_biUnion.1 h
      obtain ⟨M,hM,e⟩:=mem_image.1 h
      have E := congrArg List.reverse e
      simp at E
      obtain ⟨rfl,rfl⟩:=E
      exact ⟨hj,hM⟩

theorem sum_last {α : Type*} [DecidableEq α] (S : Finset α) (hS : S.Nonempty) (f : List α→ℝ) :
    (∑ L∈ps S,f L)=∑ i∈S,∑ L∈ps (S.erase i),f (L++[i]) := by
  rw [last_partition S hS,sum_biUnion]
  · apply sum_congr rfl
    intro i hi
    exact sum_image (fun _ _ _ _ E=>List.append_cancel_right E)
  · intro i hi j hj hij
    apply disjoint_left.2
    intro L h1 h2
    obtain ⟨M,hM,eM⟩ := mem_image.1 h1
    obtain ⟨N,hN,eN⟩ := mem_image.1 h2
    have H := congrArg List.reverse (eM.trans eN.symm)
    simp at H
    exact hij H.1

theorem sum_reverse {α : Type*} [DecidableEq α] (S : Finset α) (f : List α→ℝ) :
    (∑ L∈ps S,f L.reverse)=∑ L∈ps S,f L := by
  exact sum_bij' (fun L _=>L.reverse) (fun L _=>L.reverse)
    (fun L h=>(ps_reverse S L).2 h) (fun L h=>(ps_reverse S L).2 h)
    (fun L _=>List.reverse_reverse L) (fun L _=>List.reverse_reverse L) (fun _ _=>rfl)

#print axioms sum_last
#print axioms sum_reverse
end
end ManySure
