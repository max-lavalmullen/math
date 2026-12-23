import MathProofs.OrderValueHorizonClosure
namespace OrderValue
open MeasureTheory Filter Topology Set Finset
noncomputable section
set_option maxHeartbeats 1500000

/-- The nonnegative amount of mean carried at infinity, per marginal. -/
def escapedMean {n k:ℕ}(D:HorizonMomentData n k)(i:Fin n):ℝ:=
  ∑ j,(if D.1 i j=0 then D.2.1 i j else 0)

def freeCutoff {n k:ℕ}(D:HorizonMomentData n k)(i:Fin n):ℝ:=
  ∑ j,D.2.1 i j/D.1 i j

theorem escapedMean_nonneg {n k:ℕ}{m:Fin n→ℝ}{D:HorizonMomentData n k}
    (h:D∈freeAdmissible m)(i:Fin n):0≤escapedMean D i:=by
  unfold escapedMean
  apply sum_nonneg
  intro j hj
  split_ifs
  · exact (free_coords h i j).2.1.1
  · rfl

theorem escapedMean_eq_missing {n k:ℕ}{m:Fin n→ℝ}{D:HorizonMomentData n k}
    (h:D∈freeAdmissible m)(i:Fin n):
    mu (realizedFreeLaw h i)+escapedMean D i=m i:=by
  rw [←(free_sums h i).2]
  unfold mu escapedMean momMean
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  change D.1 i j*(D.2.1 i j/D.1 i j)+(if D.1 i j=0 then D.2.1 i j else 0)=D.2.1 i j
  by_cases P:D.1 i j=0
  · simp [P]
  · simp only [P,if_false,add_zero]
    field_simp [P]

theorem escapedMean_le_mean {n k:ℕ}{m:Fin n→ℝ}{D:HorizonMomentData n k}
    (h:D∈freeAdmissible m)(i:Fin n):escapedMean D i≤m i:=by
  have H:=escapedMean_eq_missing h i
  have N:0≤mu (realizedFreeLaw h i):=sum_nonneg (fun j _=>mul_nonneg ((realizedFreeLaw h i).pp j) ((realizedFreeLaw h i).xp j))
  linarith

theorem noEscapedMoment_iff_zero {n k:ℕ}{m:Fin n→ℝ}{D:HorizonMomentData n k}
    (h:D∈freeAdmissible m):noEscapedMoment D↔∀ i,escapedMean D i=0:=by
  constructor
  · intro H i
    unfold escapedMean
    apply sum_eq_zero
    intro j hj
    by_cases P:D.1 i j=0
    · simp [P,H i j P]
    · simp [P]
  · intro H i j P
    have E:D.2.1 i j≤escapedMean D i:=by
      unfold escapedMean
      have A:=single_le_sum (f:=fun l=>if D.1 i l=0 then D.2.1 i l else 0)
        (fun l _=>by change 0≤(if D.1 i l=0 then D.2.1 i l else 0); split_ifs; exact (free_coords h i l).2.1.1; rfl) (mem_univ j)
      simpa only [P,if_true] using A
    exact le_antisymm (E.trans (le_of_eq (H i))) (free_coords h i j).2.1.1

theorem freeStage_ghost_decomposition {n k:ℕ}{m:Fin n→ℝ}{D:HorizonMomentData n k}
    (h:D∈freeAdmissible m)(i:Fin n)(t:ℝ):
    momStage D i t=stop (realizedFreeLaw h i) t+escapedMean D i:=by
  unfold stop momStage escapedMean
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  change max (D.2.1 i j) (D.1 i j*t)=D.1 i j*max (D.2.1 i j/D.1 i j) t+
    (if D.1 i j=0 then D.2.1 i j else 0)
  by_cases P:D.1 i j=0
  · simp [P,max_eq_left (free_coords h i j).2.1.1]
  · simp only [P,if_false,add_zero]
    rw [mul_max_of_nonneg _ _ (free_coords h i j).1.1]
    congr 1
    field_simp [P]

theorem freeStage_eventual_affine {n k:ℕ}{m:Fin n→ℝ}{D:HorizonMomentData n k}
    (h:D∈freeAdmissible m)(i:Fin n){t:ℝ}(ht:freeCutoff D i≤t):
    momStage D i t=t+escapedMean D i:=by
  rw [freeStage_ghost_decomposition h]
  congr 1
  unfold stop
  calc
    _ = ∑ j,(realizedFreeLaw h i).p j*t:=by
      apply sum_congr rfl
      intro j hj
      congr 1
      apply max_eq_right
      change D.2.1 i j/D.1 i j≤t
      exact (single_le_sum (fun l _=>div_nonneg (free_coords h i l).2.1.1 (free_coords h i l).1.1) (mem_univ j)).trans ht
    _ = t:=by rw [←sum_mul,(realizedFreeLaw h i).mass,one_mul]

theorem escapedMean_stage_identifiable {n k l:ℕ}{m:Fin n→ℝ}
    {D:HorizonMomentData n k}{E:HorizonMomentData n l}
    (hD:D∈freeAdmissible m)(hE:E∈freeAdmissible m)(i:Fin n)
    (H:momStage D i=momStage E i):escapedMean D i=escapedMean E i:=by
  let t:=max (freeCutoff D i) (freeCutoff E i)
  have D1:=freeStage_eventual_affine hD i (le_max_left (freeCutoff D i) (freeCutoff E i))
  have E1:=freeStage_eventual_affine hE i (le_max_right (freeCutoff D i) (freeCutoff E i))
  rw [H,E1] at D1
  linarith

/-- Every sequence of actual fixed-mean value pairs has an exactly
value-preserving finite-law selection whose mass/mean coordinates have a
convergent subsequence. No assertion about uncompressed original marginals
is inferred from the compressed subsequence. -/
theorem horizon_compactified_subsequence {n:ℕ}(m:Fin n→ℝ)(y:ℕ→ℝ×ℝ)
    (hy:∀ r,y r∈horizonPairs m):
    ∃ (W:ℕ→Fin n→Law (horizonSize n)) (D:HorizonMomentData n (horizonSize n)),
      D∈freeAdmissible m ∧
      (∀ r i,mu (W r i)=m i) ∧
      (∀ r,freeValues (freeData (W r))=y r) ∧
      ∃ φ:ℕ→ℕ,StrictMono φ ∧ Tendsto (fun r=>freeData (W (φ r))) atTop (𝓝 D) ∧
        Tendsto (y ∘ φ) atTop (𝓝 (freeValues D)):=by
  have H(r:ℕ):∃ W:Fin n→Law (horizonSize n),(∀ i,mu (W i)=m i) ∧
      freeValues (freeData W)=y r:=by
    obtain ⟨W,M,E⟩:=horizonPairs_exact m ▸ hy r
    refine ⟨W,M,?_⟩
    unfold freeValues momHidden momRevealed
    rw [freeData_stage,E]
  choose W M E using H
  obtain ⟨D,hD,φ,hφ,T⟩:=(free_compact m).tendsto_subseq (fun r=>freeData_admissible m (W r) (M r))
  refine ⟨W,D,hD,M,E,φ,hφ,T,?_⟩
  have T' := freeValues_cont.continuousAt.tendsto.comp T
  simpa only [Function.comp_def,E] using T'

#print axioms horizon_compactified_subsequence
#print axioms escapedMean_eq_missing
#print axioms noEscapedMoment_iff_zero
#print axioms freeStage_ghost_decomposition
#print axioms freeStage_eventual_affine
#print axioms escapedMean_stage_identifiable
end
end OrderValue
