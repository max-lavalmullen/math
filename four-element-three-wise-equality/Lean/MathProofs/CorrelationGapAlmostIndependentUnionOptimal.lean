import MathProofs.CorrelationGapAlmostIndependentTwoTests

namespace MathProofs.CorrelationGapAlmostIndependent
open scoped BigOperators
open MathProofs.CorrelationGapFinite (productLaw weight expect total Admissible HasMarginals)
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

private theorem pair_atom (x : I → ℝ) (k i : I) (hi : i ≠ k) :
    ∃ S : Bundle I, parity S=1 ∧
      productLaw x S=x k*x i*(∏ j ∈ (Finset.univ.erase k).erase i,(1-x j)) := by
  classical
  let S := toggle k (toggle i (noneOn : Bundle I))
  have hIk : i∈(Finset.univ.erase k : Finset I) :=
    Finset.mem_erase.mpr ⟨hi,Finset.mem_univ _⟩
  have h0 : S k=true := by
    simp [S,toggle_same,toggle_other hi.symm,noneOn]
  have h1 : S i=true := by
    simp [S,toggle_same,toggle_other hi,noneOn]
  have h (j : I) (hj : j∈(Finset.univ.erase k : Finset I).erase i) : S j=false := by
    have p := Finset.mem_erase.mp hj
    have q := Finset.mem_erase.mp p.2
    simp [S,toggle_other p.1,toggle_other q.1,noneOn]
  refine ⟨S,by simp [S,parity_toggle,parity_noneOn],?_⟩
  unfold productLaw
  rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ k),
    ← Finset.prod_erase_mul (Finset.univ.erase k) _ hIk, h0,h1]
  have ep : (∏ j ∈ (Finset.univ.erase k).erase i,weight x j (S j)) =
      ∏ j ∈ (Finset.univ.erase k).erase i,(1-x j) := by
    apply Finset.prod_congr rfl
    intro j hj
    simp [h j hj,weight]
  rw [ep]
  simp only [weight,if_true]
  ring

private theorem productLaw_noneOn (x : I → ℝ) :
    productLaw x noneOn = ∏ i, (1-x i) := by
  simp [productLaw,noneOn,weight]

/-- The full union is always the limiting test. The even atom with just
the deleted coordinate and one remaining coordinate present already
proves it; the argument does not require a closed formula for the parity
endpoint. -/
theorem full_test_le_proper_test (x : I → ℝ) (hx : ∀ i,0≤x i ∧ x i≤1)
    (hc : 1<Fintype.card I) (hs0 : 0<total x)
    (k : I) (hk : ∀ i, x k≤x i)
    (T : Bundle I) (hmin : ∀ S, parity S=1 → productLaw x T≤productLaw x S) :
    (1-productLaw x noneOn+productLaw x T)/total x ≤
      independentRetention x (Finset.univ.erase k) := by
  classical
  let B := (Finset.univ : Finset I).erase k
  let b := siteMass x B
  let h := independentHit x B
  let s := total x
  let y := x k
  have y0 : 0≤y := (hx k).1
  have b0 : 0<b := erase_min_positive x (fun i => (hx i).1) hc hs0 k hk
  have eS : b+y=s := Finset.sum_erase_add Finset.univ x (Finset.mem_univ k)
  have hnB : B.Nonempty := by
    by_contra hh
    have he : B=∅ := Finset.not_nonempty_iff_eq_empty.mp hh
    have oz : b=0 := by simp [b,siteMass,he]
    exact b0.ne' oz
  obtain ⟨i,hi⟩ := hnB
  have hi' : i≠k := (Finset.mem_erase.mp hi).1
  let C := B.erase i
  let P : ℝ := ∏ j∈C,(1-x j)
  let d := siteMass x C
  obtain ⟨S,hS,ep⟩ := pair_atom x k i hi'
  have atom : productLaw x T≤y*x i*P := by
    simpa only [y,P,C,B,ep] using hmin S hS
  have prod_recurse : (∏ j∈B,(1-x j))=P*(1-x i) :=
    (Finset.prod_erase_mul B _ hi).symm
  have mass_recurse : d+x i=b := Finset.sum_erase_add B x hi
  have h_recurse : h=1-P*(1-x i) := by
    dsimp only [h,independentHit]; rw [prod_recurse]
  have hp := MathProofs.CorrelationGapFinite.product_failure_times_one_add_sum x hx C
  change P*(1+d) ≤ 1 at hp
  have margin : b*(x i*P)≤h-b*(1-h) := by
    rw [h_recurse,← mass_recurse]
    nlinarith only [hp]
  have atom_b := mul_le_mul_of_nonneg_left atom b0.le
  have margin_y := mul_le_mul_of_nonneg_left margin y0
  have combine : (h+y*(1-h)+productLaw x T)*b≤h*s := by
    rw [← eS]
    nlinarith only [atom_b,margin_y]
  have full : 1-productLaw x noneOn=h+y*(1-h) := by
    rw [productLaw_noneOn,← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ k)]
    change 1-(∏ j∈B,(1-x j))*(1-y)=h+y*(1-h)
    unfold h independentHit
    ring
  change (1-productLaw x noneOn+productLaw x T)/s≤scalarRetention b h
  unfold scalarRetention
  rw [if_neg b0.ne', full]
  exact (div_le_div_iff₀ hs0 b0).mpr combine

/-- For any fixed low-total marginal vector, the only binding test is
the already characterized optimal full-union probability. In particular
the full OR, not just some subset OR, supplies sharpness. -/
theorem sharp_retention_union_only
    (x : I → ℝ) (hx : ∀ i,0≤x i ∧ x i≤1)
    (hc : 1 < Fintype.card I) (hs0 : 0 < total x) (hs1 : total x ≤ 1) :
    ∃ T : Bundle I, parity T = 1 ∧
      (∀ S, parity S = 1 → productLaw x T ≤ productLaw x S) ∧
      ∀ r : ℝ,
        (∀ (f : Bundle I → ℝ) (p : Law I), Admissible f → HasMarginals p x →
          ∃ q, IsAlmostIndependent x q ∧ r*expect p f≤expect q f) ↔
        (r*total x≤1-productLaw x noneOn+productLaw x T) := by
  obtain ⟨k,_,hk⟩ := Finset.exists_min_image (Finset.univ : Finset I) x
    (Finset.card_pos.mp (by rw [Finset.card_univ]; omega))
  have hk' (i : I) : x k ≤ x i := hk i (Finset.mem_univ _)
  obtain ⟨T,hT,hmin,H⟩ := sharp_retention_two_tests x hx hc hs0 hs1 k hk'
  refine ⟨T,hT,hmin,fun r => (H r).trans ?_⟩
  constructor
  · exact And.left
  · intro hr
    refine ⟨hr,?_⟩
    exact ((le_div_iff₀ hs0).mpr hr).trans
      (full_test_le_proper_test x hx hc hs0 k hk' T hmin)

end

#print axioms full_test_le_proper_test
#print axioms sharp_retention_union_only

end MathProofs.CorrelationGapAlmostIndependent
