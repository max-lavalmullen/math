import MathProofs.OrderValueActiveCounts.AverageActiveRecurrences
import MathProofs.OrderValueActiveSecondOrder.Threshold
namespace OrderValue
namespace HeterogeneousSure
open Finset
noncomputable section
variable {α:Type*}[DecidableEq α]

/-- The expected value of a monotone set function on a uniformly drawn
subset is monotone in subset cardinality. -/
theorem subsetAvg_mono_rank (U:Finset α)(r:ℕ)(hr:r+1≤U.card)(f:Finset α→ℝ)
    (hf:Monotone f):subsetAvg U r f≤subsetAvg U (r+1) f:=by
  have W:(∑ T∈U.powersetCard (r+1),∑ i∈T,f (T.erase i))≤
      ∑ T∈U.powersetCard (r+1),((r+1:ℕ):ℝ)*f T:=by
    apply sum_le_sum
    intro T ht
    have E:= (mem_powersetCard.mp ht).2
    calc
      _≤∑ i∈T,f T:=sum_le_sum (fun i _=>hf (erase_subset i T))
      _=_:=by simp [E,nsmul_eq_mul]
  rw [sum_delete_incidence,←mul_sum] at W
  let a:ℝ:=U.card.choose (r+1)
  let b:ℝ:=U.card.choose r
  let c:ℝ:=((r+1:ℕ):ℝ)
  let d:ℝ:=((U.card-r:ℕ):ℝ)
  have ap:0<a:=by dsimp [a];exact_mod_cast Nat.choose_pos hr
  have bp:0<b:=by dsimp [b];exact_mod_cast Nat.choose_pos (show r≤U.card by omega)
  have cp:0<c:=by dsimp [c];positivity
  have E:a*c=b*d:=by dsimp [a,b,c,d];exact_mod_cast Nat.choose_succ_right_eq U.card r
  change d*(∑ T∈U.powersetCard r,f T)≤c*(∑ T∈U.powersetCard (r+1),f T) at W
  unfold subsetAvg
  change (∑ T∈U.powersetCard r,f T)/b≤(∑ T∈U.powersetCard (r+1),f T)/a
  apply (div_le_div_iff₀ bp ap).mpr
  apply (mul_le_mul_left cp).mp
  have H:=mul_le_mul_of_nonneg_left W bp.le
  have Q:=congrArg (fun z:ℝ=>z*(∑ T∈U.powersetCard r,f T)) E
  nlinarith only [H,Q]

/-- Partial sums of a nondecreasing real profile have nondecreasing
arithmetic means. Proved via pairwise comparison instead of convexity. -/
theorem prefix_average_mono (f:ℕ→ℝ)(h:Monotone f)(r s:ℕ)(rp:0<r)(rs:r≤s):
    (s:ℝ)*(∑ i∈range r,f i)≤(r:ℝ)*(∑ i∈range s,f i):=by
  induction s,rs using Nat.le_induction with
  | base=>rfl
  | succ s hs ih=>
    have W:(∑ i∈range r,f i)≤(r:ℝ)*f s:=by
      calc
        _≤∑ i∈range r,f s:=by apply sum_le_sum;intro i hi;exact h ((mem_range.mp hi).le.trans hs)
        _=_:=by simp [nsmul_eq_mul]
    rw [sum_range_succ,Nat.cast_succ]
    nlinarith only [ih,W]

variable {F:ℝ→ℝ}{c:α→NNReal}{B:ℝ}{U:Finset α}

/-- The averaged revealed increment has monotone average per rank. -/
theorem averaged_V_rank_ratio (M:Recurrences F c B U)(hF:StageShape F)(muB:F 0≤B)
    (act:∀ i∈U,B≤F (c i))(r s:ℕ)(rp:1≤r)(rs:r≤s)(sm:s≤U.card):
    (s:ℝ)*subsetAvg U r (subsetV M)≤(r:ℝ)*subsetAvg U s (subsetV M):=by
  let f (i:ℕ):ℝ:=subsetAvg U (min (i+1) U.card) (fun T=>F (top c T)-B)
  have monoSet:Monotone (fun T:Finset α=>F (top c T)-B):=by
    intro S T h
    exact sub_le_sub_right (hF.mono (top_mono c h)) B
  have rankMono:∀ a b:ℕ, a≤b → b≤U.card →
      subsetAvg U a (fun T=>F (top c T)-B)≤subsetAvg U b (fun T=>F (top c T)-B):=by
    intro a b ab
    induction b,ab using Nat.le_induction with
    | base=>intro _;rfl
    | succ b ab ih=>intro bm;exact (ih (by omega)).trans (subsetAvg_mono_rank U b bm _ monoSet)
  have mf:Monotone f:=by
    intro i j ij
    exact rankMono _ _ (min_le_min_right _ (by omega)) (min_le_right _ _)
  have eq (n:ℕ)(nm:n≤U.card):subsetAvg U n (subsetV M)=∑ j∈range n,f j:=by
    rw [averaged_V_sum M hF muB act n nm]
    apply sum_congr rfl
    intro j hj
    change subsetAvg U (j+1) _=subsetAvg U (min (j+1) U.card) _
    rw [min_eq_left (by have I:=mem_range.mp hj;omega)]
  rw [eq r (rs.trans sm),eq s sm]
  exact prefix_average_mono f mf r s (by omega) rs

theorem averaged_V_nonneg_rank (M:Recurrences F c B U)(r:ℕ):0≤subsetAvg U r (subsetV M):=by
  unfold subsetAvg
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply sum_nonneg
  intro T ht
  unfold subsetV
  exact mul_nonneg (by positivity) (sub_nonneg.mpr (r_ge M T (mem_powersetCard.mp ht).1))

#print axioms averaged_V_rank_ratio
#print axioms averaged_V_nonneg_rank

#print axioms subsetAvg_mono_rank
#print axioms prefix_average_mono
end
end HeterogeneousSure
end OrderValue
