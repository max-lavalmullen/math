import MathProofs.DecisionStoppingAdviceSeedLaw
import MathProofs.DecisionStoppingAdviceAsymPrior
namespace DecisionStoppingAdvice
open Finset
noncomputable section
variable {q d m : ℕ}

theorem plateau_gain_lt_one (r : ℝ) (R : 1 ≤ r) (M t d : ℕ) (Mt : M ≤ t) (M0 : 0 < M)
    (H : M < t+d) : plateauGain r M t d<1 := by
  have RP : 0 < r := by linarith
  have P : 1 ≤ r^d := one_le_pow₀ R
  have T : 0 < (t:ℝ) := by exact_mod_cast (lt_of_lt_of_le M0 Mt)
  have N : 0 ≤ geoPrefix r d := geoPrefix_nonneg r RP.le d
  have D : 0 < (t:ℝ)*r^d+geoPrefix r d := by positivity
  unfold plateauGain
  apply (div_lt_iff₀ D).2
  by_cases h : M < t
  · have E : (M:ℝ)+1 ≤ t := by exact_mod_cast h
    nlinarith [mul_nonneg (sub_nonneg.mpr E) (pow_nonneg RP.le d)]
  · have E : M=t := by omega
    have dP : d≠0 := by omega
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero dP
    have V := geoPrefix_succ_ge_one r RP.le j
    subst t
    nlinarith

theorem maxWeight_prefix (r g z : ℝ) (l : Fin (d+1)) :
    (∑ i : Fin (d+1),if i < l then maxWeight r g z i.val else 0)=
      ∑ i∈range l.val,maxWeight r g z i := by
  change (∑ i : Fin (d+1),if i.val < l.val then maxWeight r g z i.val else 0)=_
  rw [Fin.sum_univ_eq_sum_range (fun i=>if i < l.val then maxWeight r g z i else 0)]
  symm
  calc
    _ = ∑ i∈range l.val,if i < l.val then maxWeight r g z i else 0 := by
      apply sum_congr rfl;intro i hi;rw [if_pos (mem_range.mp hi)]
    _ = _ := sum_subset (range_subset.mpr l.isLt.le) fun i _ hi=>by rw [if_neg (show ¬i < l.val from fun h=>hi (mem_range.mpr h))]

theorem plateau_equalizer (r : ℝ) (R : 1 ≤ r) (H : m ≤ q) (M : 0 < m) (HN : m < q+d)
    (Z0 : 0 ≤ plateauFirst r (m+1) (q+1) d)
    (ZG : plateauFirst r (m+1) (q+1) d ≤ plateauGain r (m+1) (q+1) d) :
    let g := plateauGain r (m+1) (q+1) d
    let z := plateauFirst r (m+1) (q+1) d
    let p := (g-z)/(1-z)
    let W : Fin (d+1)→ℝ := fun i=>maxWeight r g z i.val
    let π : PlateauSeed q d→ℝ := seedWeight W p
    (∀ u,0 ≤ π u) ∧ (∑ u,π u=1) ∧
    ∀ k : Fin (q+d+1),bookInclusion π (seedDecoder H M) k-(r-1)*bookEarly π (seedDecoder H M) k=g := by
  dsimp only
  let g := plateauGain r (m+1) (q+1) d
  let z := plateauFirst r (m+1) (q+1) d
  let p := (g-z)/(1-z)
  let W : Fin (d+1)→ℝ := fun i=>maxWeight r g z i.val
  let π : PlateauSeed q d→ℝ := seedWeight W p
  change (∀ u,0 ≤ π u) ∧ (∑ u,π u=1) ∧
    ∀ k,bookInclusion π (seedDecoder H M) k-(r-1)*bookEarly π (seedDecoder H M) k=g
  obtain ⟨GP,GU,_,_,_⟩ := plateau_gain_properties r R (m+1) (q+1) d (by omega) (by omega)
  have G1 : g < 1 := plateau_gain_lt_one r R (m+1) (q+1) d (by omega) (by omega) (by omega)
  have Z1 : z < 1 := lt_of_le_of_lt ZG G1
  have E : ((q+1:ℕ):ℝ)*g=(m:ℝ)+z := by
    dsimp [z,plateauFirst,g];push_cast;ring
  have T : 1 < ((q+1:ℕ):ℝ) := by exact_mod_cast (show 1 < q+1 by omega)
  obtain ⟨PN,PU,Sp,Se⟩ := plateau_inclusion_algebra g z ((m+1:ℕ):ℝ) ((q+1:ℕ):ℝ) GP.le GU Z0 ZG Z1 T (by convert E using 1 <;> push_cast <;> ring)
  obtain ⟨WN,WS⟩ := plateau_max_distribution r R (m+1) (q+1) d (by omega) (by omega) Z0
  have WS' : ∑ i,W i=1 := by rw [Fin.sum_univ_eq_sum_range (fun i=>maxWeight r g z i)];exact WS
  refine ⟨seedWeight_nonneg W (fun i=>WN i.val) p PN PU,seed_sum W WS' p,fun k=>?_⟩
  have W0 : W 0=z := rfl
  by_cases h : k.val < q
  · let a : Fin q := ⟨k.val,h⟩
    have K : k=earlyEmbed q d a := Fin.ext rfl
    rw [K,early_inclusion H M W WS' p,early_early H M W p,W0,mul_zero,sub_zero]
    have V : W 0*((m:ℝ)/q)+(1-W 0)*(((m:ℝ)-p)/q)=g := by
      rw [W0]
      simpa [p,mul_div_assoc] using Se
    simpa [W0] using V
  · let l : Fin (d+1) := ⟨k.val-q,by omega⟩
    have K : k=topDate q l := by apply Fin.ext;change k.val=q+(k.val-q);omega
    rw [K,top_inclusion H M W WS' p,top_early H M W p]
    by_cases hl : l=0
    · rw [hl]
      simp [W0,p,Sp]
    · rw [if_neg hl]
      change maxWeight r g z l.val-(r-1)*(∑ i : Fin (d+1),if i < l then maxWeight r g z i.val else 0)=g
      rw [maxWeight_prefix]
      obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (show l.val≠0 from fun h=>hl (Fin.ext h))
      rw [hj]
      exact maxWeight_equalizer r g z j

theorem plateau_primal_exact (r : ℝ) (R : 1 ≤ r) (H : m ≤ q) (M : 0 < m) (HN : m < q+d)
    (Z0 : 0 ≤ plateauFirst r (m+1) (q+1) d)
    (ZG : plateauFirst r (m+1) (q+1) d ≤ plateauGain r (m+1) (q+1) d) :
    ∃ (π : PlateauSeed q d→ℝ) (E : PlateauSeed q d→Fin (q+d+1)→Fin (m+1)→ℝ)
      (D : PlateauSeed q d→Fin (m+1)→Fin (q+d+1)→ℝ),
      (∀ u,0 ≤ π u) ∧ (∑ u,π u=1) ∧
      (∀ u k z,0 ≤ E u k z) ∧ (∀ u k,∑ z,E u k z=1) ∧
      (∀ u z j,0 ≤ D u z j) ∧ (∀ u z,∑ j,D u z j=1) ∧
      ∀ k, (∑ u,π u*privateRisk r 1 (E u) (D u) k)=1-plateauGain r (m+1) (q+1) d := by
  obtain ⟨PN,PS,K⟩ := plateau_equalizer r R H M HN Z0 ZG
  obtain ⟨E,D,EN,ES,DN,DS,S⟩ := book_mixture_implements r _ PS (seedDecoder H M)
  refine ⟨_,E,D,PN,PS,EN,ES,DN,DS,fun k=>?_⟩
  rw [S]
  linarith only [K k]

#print axioms plateau_gain_lt_one
#print axioms plateau_equalizer
#print axioms plateau_primal_exact
end
end DecisionStoppingAdvice
