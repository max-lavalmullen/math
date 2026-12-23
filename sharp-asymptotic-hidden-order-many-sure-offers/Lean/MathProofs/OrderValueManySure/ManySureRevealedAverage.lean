import MathProofs.OrderValueManySure.ManySurePermutation
namespace ManySure
open OrderValue Finset
open scoped BigOperators
noncomputable section

theorem special_mem {n : ℕ} (a b : Fin n) (L : List (Fin n)) (i : Fin n) :
    i∈specialOnly a b L↔i∈L∧(i=a∨i=b) := by simp [specialOnly]

theorem special_one {n : ℕ} (a b : Fin n) (L : List (Fin n)) (hN : L.Nodup)
    (ha : a∈L) (hb : b∉L) : specialOnly a b L=[a] := by
  have hn : (specialOnly a b L).Nodup := hN.filter _
  have P : List.Perm (specialOnly a b L) [a] := by
    apply (List.perm_ext_iff_of_nodup hn (by simp)).2
    intro i
    rw [special_mem,List.mem_singleton]
    constructor
    · rintro ⟨hi,rfl|rfl⟩
      · rfl
      · exact False.elim (hb hi)
    · rintro rfl; exact ⟨ha,Or.inl rfl⟩
  exact List.perm_singleton.mp P

theorem specialOnly_swap {n : ℕ} (a b : Fin n) (L : List (Fin n)) :
    specialOnly a b L=specialOnly b a L := by
  unfold specialOnly
  congr 1
  funext i
  exact Bool.or_comm _ _

theorem special_two {n : ℕ} (a b : Fin n) (L : List (Fin n)) (hN : L.Nodup)
    (hab : a≠b) (ha : a∈L) (hb : b∈L) :
    specialOnly a b L=[a,b]∨specialOnly a b L=[b,a] := by
  have hn : (specialOnly a b L).Nodup := hN.filter _
  have P : List.Perm (specialOnly a b L) [a,b] := by
    apply (List.perm_ext_iff_of_nodup hn (by simp [hab])).2
    intro i
    rw [special_mem]
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    constructor
    · exact And.right
    · rintro (rfl|rfl)
      · exact ⟨ha,Or.inl rfl⟩
      · exact ⟨hb,Or.inr rfl⟩
  obtain ⟨i,j,E⟩ := List.length_eq_two.mp (by simpa using P.length_eq)
  rw [E] at hn P ⊢
  have hi : i=a∨i=b := by simpa using P.mem_iff.1 (by simp)
  have hj : j=a∨j=b := by simpa using P.mem_iff.1 (by simp)
  rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> simp_all

theorem paired_prefix_sum {n : ℕ} (a b i : Fin n) (A B : ℝ→ℝ) (hab : a≠b)
    (hA : ∀ t,1≤A t) (hB : ∀ t,1≤B t) (hA0 : A 0=1) (hB0 : B 0=1)
    (S : Finset (Fin n)) (ha : a∈S) (hb : b∈S) :
    (∑ L∈ps S,revealedStage (maps a b A B) (L++[i]))=
      ((S.card.factorial:ℕ):ℝ)*(A (B 1)+B (A 1))/2 := by
  let f := fun L : List (Fin n)=>revealedStage (maps a b A B) (L++[i])
  have hPair : ∀ L∈ps S,f L+f L.reverse=A (B 1)+B (A 1) := by
    intro L hL
    obtain ⟨hn,hm⟩ := (mem_ps S L).1 hL
    have H := special_two a b L hn hab ((hm a).2 ha) ((hm b).2 hb)
    have E : specialOnly a b L.reverse=(specialOnly a b L).reverse := by simp [specialOnly]
    rcases H with H|H
    · have Hr : specialOnly a b L.reverse=[b,a] := by rw [E,H]; rfl
      dsimp [f]
      rw [revealed_ab a b A B hab hA hB hA0 hB0 L i H,revealed_ba a b A B hab hA hB hA0 hB0 L.reverse i Hr]
    · have Hr : specialOnly a b L.reverse=[a,b] := by rw [E,H]; rfl
      dsimp [f]
      rw [revealed_ba a b A B hab hA hB hA0 hB0 L i H,revealed_ab a b A B hab hA hB hA0 hB0 L.reverse i Hr]
      ring
  have H := sum_congr rfl hPair
  rw [sum_add_distrib,sum_reverse S f,sum_const,nsmul_eq_mul,ps_card] at H
  change (∑ L∈ps S,f L)=_
  linarith

theorem actual_revealed_formula (m : ℕ) (a b : Fin (m+2)) (A B : ℝ→ℝ)
    (hab : a≠b) (hA0 : A 0=1) (hB0 : B 0=1)
    (hA : ∀ t,1≤A t) (hB : ∀ t,1≤B t) :
    revealedOrder (maps a b A B)=revealed m A B (A 1-1) (B 1-1) := by
  let S : Finset (Fin (m+2)) := univ
  let f := fun i=>∑ L∈ps (S.erase i),revealedStage (maps a b A B) (L++[i])
  let p : ℝ := ((m+1).factorial:ℕ)
  have hc : S.card=m+2 := by simp [S]
  have hce (i : Fin (m+2)) : (S.erase i).card=m+1 := by rw [card_erase_of_mem (by simp [S]),hc]; omega
  have hfa : f a=p*B 1 := by
    dsimp [f]
    have H : ∀ L∈ps (S.erase a),revealedStage (maps a b A B) (L++[a])=B 1 := by
      intro L hL
      obtain ⟨hn,hm⟩ := (mem_ps (S.erase a) L).1 hL
      have E := special_one b a L hn ((hm b).2 (by simp [S,Ne.symm hab])) (fun h=>by simpa using (hm a).1 h)
      rw [←specialOnly_swap a b L] at E
      exact revealed_last_a a b A B hab hA hB hA0 hB0 L E
    rw [sum_congr rfl H,sum_const,nsmul_eq_mul,ps_card,hce]
  have hfb : f b=p*A 1 := by
    dsimp [f]
    have H : ∀ L∈ps (S.erase b),revealedStage (maps a b A B) (L++[b])=A 1 := by
      intro L hL
      obtain ⟨hn,hm⟩ := (mem_ps (S.erase b) L).1 hL
      have E := special_one a b L hn ((hm a).2 (by simp [S,hab])) (fun h=>by simpa using (hm b).1 h)
      exact revealed_last_b a b A B hA hB hA0 hB0 L E
    rw [sum_congr rfl H,sum_const,nsmul_eq_mul,ps_card,hce]
  have hrest : ∀ i∈(S.erase a).erase b,f i=p*(A (B 1)+B (A 1))/2 := by
    intro i hi
    have ib := (mem_erase.1 hi).1
    have ia := (mem_erase.1 (mem_erase.1 hi).2).1
    unfold f
    rw [paired_prefix_sum a b i A B hab hA hB hA0 hB0 (S.erase i)
      (by simp [S,Ne.symm ia]) (by simp [S,Ne.symm ib]),hce]
  have hS : S.Nonempty := ⟨a,by simp [S]⟩
  have E : ((S.toList.permutations.map (revealedStage (maps a b A B))).sum)=
      ∑ L∈ps S,revealedStage (maps a b A B) L := by
    unfold ps
    rw [List.sum_toFinset _ (List.nodup_permutations _ S.nodup_toList)]
  unfold revealedOrder
  change (S.toList.permutations.map (revealedStage (maps a b A B))).sum/((m+2).factorial:ℝ)=_
  rw [E,sum_last S hS]
  change (∑ i∈S,f i)/((m+2).factorial:ℝ)=_
  have hsa : a∈S := by simp [S]
  have hsb : b∈S.erase a := by simp [S,Ne.symm hab]
  have hcc : ((S.erase a).erase b).card=m := by rw [card_erase_of_mem hsb,hce]; omega
  rw [←sum_erase_add _ _ hsa,←sum_erase_add _ _ hsb,sum_congr rfl hrest,
    sum_const,nsmul_eq_mul,hcc,hfa,hfb,Nat.factorial_succ]
  unfold revealed rn p
  push_cast
  have hp : (0:ℝ)<((m+1).factorial:ℕ) := by exact_mod_cast Nat.factorial_pos (m+1)
  have hm : (m:ℝ)+2≠0 := by positivity
  rw [show 1+(B 1-1)=B 1 by ring,show 1+(A 1-1)=A 1 by ring]
  field_simp [hp.ne',hm]
  <;> ring

#print axioms actual_revealed_formula
end
end ManySure
