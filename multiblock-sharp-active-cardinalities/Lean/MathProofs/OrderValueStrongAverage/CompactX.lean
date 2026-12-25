import MathProofs.OrderValueStrongAverage.CompactFlow
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section

theorem fastX_all {m n:ℕ}(A:Fin n→Finset (Fin m))(sizes:Fin n→ℕ)
    (sz:∀ j,(A j).card=sizes j)(dj:Pairwise (fun i j=>Disjoint (A i) (A j)))
    (cover:blockUnion A=univ)(ane:∀ i,(A i).Nonempty)(j:Fin n):
    fastX m sizes (fun _=>true) j=1:=by
  let x:Fin m→ℝ:=fun i=>if i∈A j then 1/(sizes j:ℝ) else 0
  let f:Finset (Fin m)→ℝ:=fun S=>(∑ i∈S,x i)/(S.card:ℝ)
  have sizepos:0<(sizes j:ℝ):=by
    rw [←sz j]
    exact_mod_cast card_pos.mpr (ane j)
  have sumx:(∑ i:Fin m,x i)=1:=by
    simp only [x,←sum_filter,sum_const,nsmul_eq_mul,sz]
    field_simp
    exact sz j
  have mp:0<(m:ℝ):=by
    have H:(A j).card≤m:=by simpa using card_le_univ (A j)
    have J:=card_pos.mpr (ane j)
    exact_mod_cast (show 0<m by omega)
  have nonempty:(univ:Finset (Fin m)).Nonempty:=by
    rcases ane j with ⟨i,_⟩
    exact ⟨i,mem_univ i⟩
  have avgx:average x (univ:Finset (Fin m))=1/(m:ℝ):=by
    simp [average,sumx]
  have each (r:ℕ)(hr:r∈range m):subsetAvg (univ:Finset (Fin m)) (r+1) f=1/(m:ℝ):=by
    have R:r+1≤(univ:Finset (Fin m)).card:=by
      simp only [card_univ,Fintype.card_fin]
      exact mem_range.mp hr
    have H:=subsetAvg_sum (univ:Finset (Fin m)) nonempty (r+1) R x
    rw [avgx] at H
    unfold subsetAvg f at *
    have E:(∑ S∈(univ:Finset (Fin m)).powersetCard (r+1),(∑ i∈S,x i)/(S.card:ℝ))=
        (∑ S∈(univ:Finset (Fin m)).powersetCard (r+1),∑ i∈S,x i)/((r+1:ℕ):ℝ):=by
      rw [sum_div]
      apply sum_congr rfl
      intro S hS
      rw [(mem_powersetCard.mp hS).2]
    rw [E,div_right_comm,H]
    have rp:0<((r+1:ℕ):ℝ):=by positivity
    field_simp <;> ring
  have total:(∑ r∈range m,subsetAvg univ (r+1) f)=1:=by
    rw [sum_congr rfl each]
    simp only [sum_const,card_range,nsmul_eq_mul]
    field_simp
  have E:=total_multiAvg A dj f
  rw [cover,card_univ,Fintype.card_fin,total] at E
  have J:∀ k∈countGrid A,multiAvg A k (fun T=>f (blockUnion T))=
      ((k j:ℝ)/(sizes j:ℝ))/((∑ i,k i:ℕ):ℝ):=by
    intro k hk
    have H:=mem_countGrid.mp hk
    rw [←multiAvg_const A k H (((k j:ℝ)/(sizes j:ℝ))/((∑ i,k i:ℕ):ℝ))]
    apply multiAvg_congr
    intro T ht
    have h:=mem_blockProduct.mp ht
    have cd:(blockUnion T).card=∑ i,k i:=by
      rw [blockUnion_card dj (fun i=>(h i).1)]
      exact sum_congr rfl (fun i _=>(h i).2)
    unfold f x
    rw [cd,←sum_filter]
    have filt:(blockUnion T).filter (fun i=>i∈A j)=T j:=by
      rw [filter_mem_eq_inter,blockUnion_inter dj (fun i=>(h i).1)]
    rw [filt,sum_const,nsmul_eq_mul,(h j).2]
    ring
  rw [←fastGrid_eq A sizes sz] at E
  have E':1=∑ k∈fastGrid sizes,(multiWeight A k:ℝ)*(((k j:ℝ)/(sizes j:ℝ))/((∑ i,k i:ℕ):ℝ)):=by
    rw [E]
    apply sum_congr rfl
    intro k hk
    rw [J k (by rw [←fastGrid_eq A sizes sz];exact hk)]
  have C:((fastX m sizes (fun _=>true) j:ℚ):ℝ)=1:=by
    rw [E']
    unfold fastX
    push_cast
    apply sum_congr rfl
    intro k hk
    simp only [if_true,multiWeightFast,multiWeight,sz,cover,card_univ,Fintype.card_fin]
    split <;> simp_all <;> ring
  exact_mod_cast C

def compactXNeg {n:ℕ}(m:ℕ)(sizes ext:Fin n→ℕ)(choice:(Fin n→ℕ)→Bool)(j:Fin n):ℚ:=
  1-∑ k∈compactGrid ext,if choice k then 0 else
    multiWeightFast m sizes k*((k j:ℚ)/sizes j)/((∑ i,k i:ℕ):ℚ)

theorem compactXNeg_eq {m n:ℕ}(A:Fin n→Finset (Fin m))(sizes ext:Fin n→ℕ)
    (sz:∀ j,(A j).card=sizes j)(dj:Pairwise (fun i j=>Disjoint (A i) (A j)))
    (cover:blockUnion A=univ)(ane:∀ i,(A i).Nonempty)(bound:∀ j,ext j≤sizes j+1)
    (choice:(Fin n→ℕ)→Bool)(outside:∀ k∈fastGrid sizes,k∉compactGrid ext→choice k=true)(j:Fin n):
    compactXNeg m sizes ext choice j=fastX m sizes choice j:=by
  unfold compactXNeg
  have H:∑ k∈compactGrid ext,(if choice k then 0 else
      multiWeightFast m sizes k*((k j:ℚ)/sizes j)/((∑ i,k i:ℕ):ℚ))=
      ∑ k∈fastGrid sizes,(if choice k then 0 else
      multiWeightFast m sizes k*((k j:ℚ)/sizes j)/((∑ i,k i:ℕ):ℚ)):=by
    refine sum_subset ?_ ?_
    · intro k hk
      exact (mem_fastGrid sizes k).mpr (fun l=>by
        have h:=(mem_compactGrid ext k).mp hk l
        have H:=bound l
        omega)
    · intro k hk hn
      simp [outside k hk hn]
  rw [H,←fastX_all A sizes sz dj cover ane j]
  unfold fastX
  rw [←sum_sub_distrib]
  apply sum_congr rfl
  intro k hk
  cases h:choice k <;> simp [h]

#print axioms fastX_all
#print axioms compactXNeg_eq
end
end StrongAverage
end HeterogeneousSure
end OrderValue
