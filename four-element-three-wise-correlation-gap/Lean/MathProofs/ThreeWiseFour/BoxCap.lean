import MathProofs.ThreeWiseFour.BoxLaw
import MathProofs.CorrelationGapConcaveCoverage

namespace MathProofs.ConcaveCoverage.Box
open scoped BigOperators
open Finset
open CorrelationGapAlmostIndependent
open CorrelationGapFinite (productLaw expect HasMarginals Admissible empty total hit)
open MathProofs.ThreeWiseFour.Cone (encodedRayValue)
open MathProofs.ThreeWiseFour.Cone.ExactRayOrbits (rays reps)
noncomputable section

theorem fourSharpAt : SharpAt 4 1 (11/16) := by
  intro r
  rw [sharp_even_fixed_total 4 (by omega) (by decide) 1 (by norm_num) le_rfl r]
  norm_num

theorem best_is_independent {x : RV} {d : ℝ}
    (hx : ∀ i, 0≤x i ∧ x i≤1) (hd : Best x d) :
    IsAlmostIndependent x (shift x d) := by
  obtain ⟨T,hT,rfl,hm⟩ := hd
  obtain ⟨W,q,hW,hmin,rfl,hq,_⟩ := attaining_shift x hx (by decide)
  have hEq := le_antisymm (hm W hW) (hmin T hT)
  simpa only [shift,hEq] using hq

theorem best_hit {x : RV} {d : ℝ}
    (hx : ∀ i, 0≤x i ∧ x i≤1) (hd : Best x d) (a : Finset I) :
    (11/16:ℝ)*min (∑ i ∈ a,x i) 1 ≤ expect (shift x d) (hit a) := by
  obtain ⟨T,hT,rfl,hm⟩ := hd
  obtain ⟨W,q,hW,hmin,rfl,hq,hall⟩ := attaining_shift x hx (by decide)
  have hEq := le_antisymm (hm W hW) (hmin T hT)
  obtain ⟨w,hw,ha⟩ := best_coverage_witness 4 (by omega) _ fourSharpAt x hx
  simpa only [shift,hEq] using (ha a).trans (hall w hw a)

theorem low_submodular_best {x : RV} {d : ℝ}
    (hx : ∀ i, 0≤x i ∧ x i≤1) (hd : Best x d) (hs : total x≤1)
    (p : MathProofs.ThreeWiseFour.Bits.Law) (hp : HasMarginals p x)
    (f : MathProofs.ThreeWiseFour.Bits.Bundle → ℝ) (hf : Admissible f) (hz : f empty=0) :
    (11/16:ℝ)*expect p f ≤ expect (shift x d) f := by
  apply CorrelationGapFinite.compare_of_hit (by norm_num) hp (best_is_independent hx hd).1 _ f hf hz
  intro a
  have ha : ∑ i ∈ a,x i ≤ total x := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => (hx i).1)
  simpa only [min_eq_left (ha.trans hs)] using best_hit hx hd a

theorem high_maskRank_best {x : RV} {d : ℝ}
    (hx : ∀ i, 0≤x i ∧ x i≤1) (hd : Best x d) (hs : 1≤total x)
    (p : MathProofs.ThreeWiseFour.Bits.Law) (hp : HasMarginals p x) (a : Finset I) (k : ℕ) (hk : k≤4) :
    (11/16:ℝ)*expect p (maskRank a k) ≤ expect (shift x d) (maskRank a k) := by
  by_cases hk2 : 2≤k
  · by_cases ha : a=univ
    · subst a
      rw [maskRank_univ]
      have hu := expect_truncatedRank_upper hp k
      have hh : (11/16:ℝ)*expect p (truncatedRank k)≤
        (11/16:ℝ)*min (k:ℝ) (total x) := mul_le_mul_of_nonneg_left hu (by norm_num)
      apply hh.trans
      obtain ⟨T,hT,rfl,hmin⟩ := hd
      obtain ⟨S,hS,hSh⟩ := even_cell_at_most_uniform x hx (by decide)
      obtain ⟨V,hV,hVh⟩ := fullEvenCellFour_at_most_mean x fun i => (hx i).1
      have h0 := CorrelationGapFinite.productLaw_nonneg x hx T
      have hS' : productLaw x T ≤ (1/2:ℝ)^4 := (hmin S hS).trans (by simpa only [Fintype.card_fin] using hSh)
      have hB := rankFour_margin k hk2 hk x hx hs (productLaw x T) h0 hS' ((hmin V hV).trans hVh)
      unfold shift
      rw [expect_rank_shift 2 k (by omega)]
      linarith only [hB]
    · exact proper_mask_rank_retains 4 (by omega) _ fourSharpAt x hx a ha k hk2
        (shift x d) p (best_is_independent hx hd) hp
  · have h : k=0 ∨ k=1 := by omega
    rcases h with rfl | rfl
    · simp [maskRank,truncatedRank,CorrelationGapFinite.expect]
    · rw [maskRank_one]
      apply le_trans (mul_le_mul_of_nonneg_left _ (by norm_num)) (best_hit hx hd a)
      apply le_min (expect_hit_le_marginal_sum hp a)
      calc
        _ ≤ ∑ S : MathProofs.ThreeWiseFour.Bits.Bundle,p S :=
          sum_le_sum (fun S _ => mul_le_of_le_one_right (hp.nonneg S) (by unfold hit; split <;> norm_num))
        _ = 1 := hp.mass

def maskSet (m : M) : Finset I := univ.filter (fun i => MathProofs.ThreeWiseFour.Bits.decodedBundle m i = true)

def capInt (m : M) (k : Fin 5) (j : M) : ℤ :=
  Int.ofNat (min k.val (ones (maskBundle (maskSet m) (MathProofs.ThreeWiseFour.Bits.decodedBundle j))))

theorem capInt_value (m : M) (k : Fin 5) :
    encodedRayValue (capInt m k) = maskRank (maskSet m) k.val := by
  funext S
  simp only [encodedRayValue,capInt,MathProofs.ThreeWiseFour.Bits.uncoded_coded,maskRank,truncatedRank]
  exact Int.cast_natCast _


#print axioms high_maskRank_best
end
end MathProofs.ConcaveCoverage.Box
