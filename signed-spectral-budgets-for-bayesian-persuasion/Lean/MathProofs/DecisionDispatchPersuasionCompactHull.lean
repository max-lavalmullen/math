import Mathlib
namespace DecisionDispatch
open Set Finset
noncomputable section
variable {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
/-- Extend a finite convex combination to a fixed finite index set. -/
theorem persuasion_extend_sum {I J M:Type} [Fintype I] [Fintype J] [AddCommMonoid M]
    (e:I↪J) (f:J→M) (zero:∀ j,j∉Set.range e → f j=0):
    (∑ j,f j)=∑ i,f (e i):=by
  classical
  have A:(Finset.univ.map e:Finset J)⊆Finset.univ:=Finset.subset_univ _
  rw [←Finset.sum_subset A (fun j _ hj=>zero j (by
    intro H;obtain ⟨i,hi⟩:=H;exact hj (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,hi⟩)))]
  exact Finset.sum_map _ _ _
/-- A compact set in finite dimensions has a compact convex hull;
the proof explicitly pads a Carathéodory combination to dimension+1. -/
theorem persuasion_compact_convexHull (s:Set E) (hs:IsCompact s) (sn:s.Nonempty):
    IsCompact (convexHull ℝ s):=by
  classical
  let J:=Fin (Module.finrank ℝ E+1)
  let D:Set ((J→ℝ)×(J→E)):=(stdSimplex ℝ J) ×ˢ {z|∀ j,z j∈s}
  let F:((J→ℝ)×(J→E))→E:=fun v=>∑ j,v.1 j • v.2 j
  have K:IsCompact D:=(isCompact_stdSimplex J).prod (isCompact_pi_infinite (fun _=>hs))
  have C:Continuous F:=by unfold F;apply continuous_finset_sum;intro i _;fun_prop
  have eq:convexHull ℝ s=F '' D:=by
    ext x
    constructor
    · intro hx
      obtain ⟨I,inst,z,w,zs,ind,wp,ws,Eqn⟩:=eq_pos_convex_span_of_mem_convexHull hx
      letI : Fintype I:=inst
      have R:Fintype.card I≤Module.finrank ℝ E+1:=
        ind.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
      let e:I↪J:=(Fintype.equivFin I).toEmbedding.trans (Fin.castLEEmb R)
      let w':J→ℝ:=Function.extend e w (fun _=>0)
      let z':J→E:=Function.extend e z (fun _=>sn.some)
      have we(i:I):w' (e i)=w i:=e.injective.extend_apply _ _ _
      have ze(i:I):z' (e i)=z i:=e.injective.extend_apply _ _ _
      have wz(j:J) (H:j∉Set.range e):w' j=0:=Function.extend_apply' _ _ _ H
      have zz(j:J) (H:j∉Set.range e):z' j=sn.some:=Function.extend_apply' _ _ _ H
      have wn(j:J):0≤w' j:=by
        by_cases H:j∈Set.range e
        · obtain ⟨i,rfl⟩:=H;rw [we];exact (wp i).le
        · rw [wz j H]
      have zm(j:J):z' j∈s:=by
        by_cases H:j∈Set.range e
        · obtain ⟨i,rfl⟩:=H;rw [ze];exact zs ⟨i,rfl⟩
        · rw [zz j H];exact sn.some_mem
      have W:∑ j,w' j=1:=by rw [persuasion_extend_sum e w' wz];simpa only [we] using ws
      refine ⟨(w',z'),⟨⟨wn,W⟩,zm⟩,?_⟩
      change (∑ j,w' j • z' j)=x
      rw [persuasion_extend_sum e _ (fun j H=>by rw [wz j H,zero_smul])]
      simpa only [we,ze] using Eqn
    · rintro ⟨v,hv,rfl⟩
      exact (convex_convexHull ℝ s).sum_mem (fun i _=>hv.1.1 i) hv.1.2
        (fun i _=>subset_convexHull ℝ s (hv.2 i))
  rw [eq];exact K.image C
#print axioms persuasion_extend_sum
#print axioms persuasion_compact_convexHull
end
end DecisionDispatch
