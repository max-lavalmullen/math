import MathProofs.OrderValueSureFallback.FallbackWitness
namespace Fallback
open OrderValue ManySure Finset Filter Topology
noncomputable section

theorem hidden_map {k n : ℕ} (e : Fin k ↪ Fin n)
    (F : Fin k→ℝ→ℝ) (G : Fin n→ℝ→ℝ) (h : ∀ i,G (e i)=F i)
    (t : ℝ) (j : ℕ) (S : Finset (Fin k)) :
    hiddenSeeded G t j (S.map e)=hiddenSeeded F t j S := by
  induction j generalizing S with
  | zero=>rfl
  | succ j ih=>
    rw [hiddenSeeded,hiddenSeeded,card_map,sum_map]
    congr 1
    apply sum_congr rfl
    intro i hi
    rw [←map_erase,h,ih]

theorem seeded_map {k n : ℕ} (e : Fin k ↪ Fin n)
    (F : Fin k→ℝ→ℝ) (G : Fin n→ℝ→ℝ) (h : ∀ i,G (e i)=F i)
    (t : ℝ) (L : List (Fin k)) :
    seeded G t (L.map e)=seeded F t L := by
  induction L with
  | nil=>rfl
  | cons i L ih=>simp [seeded,h,ih]

theorem avg_map {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (e : ι ↪ κ)
    (j : ℕ) (S : Finset ι) (hc:S.card=j) (f : List κ→ℝ) :
    avg (S.map e) f=avg S (fun L=>f (L.map e)) := by
  induction j generalizing S f with
  | zero=>have E:=card_eq_zero.mp hc;subst S;simp [avg_empty]
  | succ j ih=>
    have H:=avg_first_mul (S.map e) f
    have I:=avg_first_mul S (fun L=>f (L.map e))
    rw [card_map,sum_map] at H
    have E : ∀ i∈S, avg ((S.map e).erase (e i)) (fun L=>f (e i::L))=
      avg (S.erase i) (fun L=>f ((i::L).map e)) := by
      intro i hi
      rw [←map_erase,ih (S.erase i) (by rw [card_erase_of_mem hi,hc];omega)]
      rfl
    rw [sum_congr rfl E] at H
    apply mul_right_cancel₀ (show (S.card:ℝ)≠0 by rw [hc];positivity)
    exact H.trans I.symm

theorem baseHidden_map {k n : ℕ} (e : Fin k ↪ Fin n)
    (F : Fin k→ℝ→ℝ) (G : Fin n→ℝ→ℝ) (h : ∀ i,G (e i)=F i)
    (S : Finset (Fin k)) : baseHidden G (S.map e)=baseHidden F S := by
  unfold baseHidden
  rw [card_map,hidden_map e F G h]

theorem baseRevealed_map {k n : ℕ} (e : Fin k ↪ Fin n)
    (F : Fin k→ℝ→ℝ) (G : Fin n→ℝ→ℝ) (h : ∀ i,G (e i)=F i)
    (S : Finset (Fin k)) : baseRevealed G (S.map e)=baseRevealed F S := by
  unfold baseRevealed
  rw [avg_map e S.card S rfl]
  unfold avg
  congr 1
  exact sum_congr rfl fun L _=>seeded_map e F G h _ L

def embed (k m : ℕ) : Fin k ↪ Fin (k+m) :=
  ⟨fun i=>⟨i.val,by have :=i.isLt;omega⟩,fun i j h=>Fin.ext (congrArg (fun z : Fin (k+m)=>z.val) h)⟩

def expand {k : ℕ} (F : Fin k→ℝ→ℝ) (m : ℕ) (i : Fin (k+m)) : ℝ→ℝ :=
  if h:i.val<k then F ⟨i.val,h⟩ else sure

theorem expand_embed {k : ℕ} (F : Fin k→ℝ→ℝ) (m : ℕ) (i : Fin k) :
    expand F m (embed k m i)=F i := by
  unfold expand embed
  simp [i.isLt]

theorem filter_embed (k m : ℕ) :
    (Finset.univ : Finset (Fin (k+m))).filter (fun i=>i.val<k)=
      (Finset.univ : Finset (Fin k)).map (embed k m) := by
  ext i
  simp only [mem_filter,mem_univ,true_and,Finset.mem_map]
  constructor
  · intro h;exact ⟨⟨i.val,h⟩,Fin.ext rfl⟩
  · rintro ⟨j,rfl⟩;exact j.isLt

def baseRetention {k : ℕ} (F : Fin k→ℝ→ℝ) :=
  baseHidden F Finset.univ/baseRevealed F Finset.univ

def expandedRetention {k : ℕ} (F : Fin k→ℝ→ℝ) (m : ℕ) :=
  hiddenOrder (expand F m)/revealedOrder (expand F m)

def admissible {k : ℕ} (F : Fin k→ℝ→ℝ) : Prop :=
  stageOK F ∧ (∀ i,ConvexOn ℝ Set.univ (F i)) ∧ ∀ i t,1≤F i t

theorem expanded_admissible {k : ℕ} (F : Fin k→ℝ→ℝ) (h : admissible F) (m : ℕ) :
    admissible (expand F m) := by
  refine ⟨?_,?_,?_⟩
  · intro i u v huv
    unfold expand;split_ifs with H
    · exact h.1 _ _ _ huv
    · exact sure_stage_OK _ _ huv
  · intro i;unfold expand;split_ifs with H
    · exact h.2.1 _
    · exact sure_stage_cv
  · intro i t;unfold expand;split_ifs with H
    · exact h.2.2 _ _
    · exact le_max_left _ _

theorem expanded_uniform {k : ℕ} (F : Fin k→ℝ→ℝ) (h : admissible F) (m : ℕ)
    (hm:0<k+m) : |expandedRetention F m-baseRetention F|≤(k:ℝ)/((k+m:ℕ):ℝ) := by
  let G:=expand F m
  have H:=expanded_admissible F h m
  let p (i : Fin (k+m)):=i.val<k
  have no' : ∀ i,¬p i→G i=sure := by
    intro i hi
    have J : ¬i.val<k:=hi
    simp [G,expand,J]
  have Q:=complete_ratio_bound G H.1 H.2.1 H.2.2 p no' Finset.univ ⟨⟨0,hm⟩,mem_univ _⟩
  change _ ≤ _ at Q
  have E : (Finset.univ : Finset (Fin (k+m))).filter p=
      (Finset.univ : Finset (Fin k)).map (embed k m):=filter_embed k m
  rw [E,baseHidden_map (embed k m) F G (expand_embed F m),baseRevealed_map (embed k m) F G (expand_embed F m),
    card_map,card_univ,Fintype.card_fin,card_univ,Fintype.card_fin,avg_revealed_eq] at Q
  rw [abs_sub_comm]
  exact Q

#print axioms expanded_uniform
end
end Fallback
