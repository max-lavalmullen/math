import MathProofs.OrderValueMomentCompactData
namespace OrderValue
open MeasureTheory Filter Topology Finset Set
noncomputable section
set_option maxHeartbeats 1500000
universe u

def momHidden {n k:ℕ}(D:HorizonMomentData n k):ℝ:=hiddenOrder (momStage D)
def momRevealed {n k:ℕ}(D:HorizonMomentData n k):ℝ:=revealedOrder (momStage D)
def momRetention {n k:ℕ}(D:HorizonMomentData n k):ℝ:=momHidden D/momRevealed D

theorem momStage_cont {n k:ℕ}(i:Fin n)(g:HorizonMomentData n k→ℝ)(hg:Continuous g):Continuous (fun D=>momStage D i (g D)):=by
  unfold momStage
  apply continuous_finset_sum
  intro j hj
  exact (by fun_prop:Continuous (fun D:HorizonMomentData n k=>D.2.1 i j)).max
    ((by fun_prop:Continuous (fun D:HorizonMomentData n k=>D.1 i j)).mul hg)

theorem momHiddenStage_cont {n k:ℕ}(l:ℕ)(S:Finset (Fin n)):Continuous (fun D:HorizonMomentData n k=>hiddenStage (momStage D) l S):=by
  induction l generalizing S with
  | zero=> simpa [hiddenStage] using (continuous_const:Continuous (fun _:HorizonMomentData n k=>(0:ℝ)))
  | succ l ih=>
    simp only [hiddenStage]
    apply Continuous.div_const
    apply continuous_finset_sum
    intro i hi
    exact momStage_cont i _ (ih _)

theorem momRevealedStage_cont {n k:ℕ}(L:List (Fin n)):Continuous (fun D:HorizonMomentData n k=>revealedStage (momStage D) L):=by
  induction L with
  | nil=>simpa [revealedStage] using (continuous_const:Continuous (fun _:HorizonMomentData n k=>(0:ℝ)))
  | cons i L ih=>exact momStage_cont i _ ih

theorem momHidden_cont {n k:ℕ}:Continuous (momHidden:HorizonMomentData n k→ℝ):=momHiddenStage_cont n Finset.univ

theorem momRevealed_cont {n k:ℕ}:Continuous (momRevealed:HorizonMomentData n k→ℝ):=by
  unfold momRevealed revealedOrder
  apply Continuous.div_const
  have C (L:List (List (Fin n))):Continuous (fun D:HorizonMomentData n k=>(L.map (revealedStage (momStage D))).sum):=by
    induction L with
    | nil=>simpa using (continuous_const:Continuous (fun _:HorizonMomentData n k=>(0:ℝ)))
    | cons l L ih=>
      simp only [List.map_cons,List.sum_cons]
      exact (momRevealedStage_cont l).add ih
  exact C _

theorem revealedStage_ge_mean {n k:ℕ}(W:Fin n→Law k)(L:List (Fin n))(i:Fin n)(hi:i∈L):
    mu (W i)≤revealedStage (fun j=>stop (W j)) L:=by
  induction L with
  | nil=>simp at hi
  | cons j L ih=>
    simp only [revealedStage]
    rcases List.mem_cons.mp hi with rfl|h
    · exact stop_ge_mu _ _
    · exact (ih h).trans (stop_ge_level _ _)

theorem revealedOrder_ge_mean {n k:ℕ}(W:Fin n→Law k)(i:Fin n):mu (W i)≤revealedOrder (fun j=>stop (W j)):=by
  unfold revealedOrder
  let L:=((Finset.univ:Finset (Fin n)).toList.permutations)
  have H (l:List (Fin n))(hl:l∈L):mu (W i)≤revealedStage (fun j=>stop (W j)) l:=by
    have HP:=List.mem_permutations.mp hl
    have A:i∈l:=HP.mem_iff.mpr (by simp)
    exact revealedStage_ge_mean W l i A
  have S (L':List (List (Fin n))) (h:∀ l∈L',mu (W i)≤revealedStage (fun j=>stop (W j)) l):
      mu (W i)*(L'.length:ℝ)≤(L'.map (revealedStage (fun j=>stop (W j)))).sum:=by
    induction L' with
    | nil=>simp
    | cons l L' ih=>
      simp only [List.length_cons,Nat.cast_succ,List.map_cons,List.sum_cons]
      rw [mul_add,mul_one]
      linarith only [h l (by simp),ih (fun l hl=>h l (by simp [hl]))]
  have E:L.length=n.factorial:=by simp [L,List.length_permutations]
  have F:0<(n.factorial:ℝ):=by positivity
  apply (le_div_iff₀ F).2
  simpa only [E] using S L H

theorem powerAdmissible_nonempty {n k:ℕ}(m V:Fin n→ℝ)(q:ℝ)(hq:0<q)(hk:0<k)
    (hm:∀ i,0≤m i)(hV:∀ i,(m i)^(q+1)≤V i):(powerAdmissible (k:=k) m V q).Nonempty:=by
  let W (i:Fin n):Law k :=
    { p := fun _ => 1/(k:ℝ)
      x := fun _ => m i
      pp := fun _ => by positivity
      xp := fun _ => hm i
      mass := by simp [show (k:ℝ)≠0 by exact_mod_cast hk.ne'] <;> field_simp [show (k:ℝ)≠0 by exact_mod_cast hk.ne'] }
  have hM(i:Fin n):mu (W i)=m i:=by
    unfold mu W
    simp [Finset.sum_const,nsmul_eq_mul] <;> field_simp [show (k:ℝ)≠0 by exact_mod_cast hk.ne'] <;> ring
  have hB(i:Fin n):panelPowerMoment (W i) (q+1)≤V i:=by
    have E:panelPowerMoment (W i) (q+1)=(m i)^(q+1):=by
      unfold panelPowerMoment W
      simp [Finset.sum_const,nsmul_eq_mul] <;> field_simp [show (k:ℝ)≠0 by exact_mod_cast hk.ne'] <;> ring
    rw [E]
    exact hV i
  exact ⟨_,powerLaw_admissible m V q hq W hM hB⟩

theorem horizonPower_revealed_pos {n k:ℕ}(m V:Fin n→ℝ)(q:ℝ)(hq:0<q)
    (hp:∃ i,0<m i)(D:HorizonMomentData n k)(h:D∈powerAdmissible m V q):0<momRevealed D:=by
  obtain ⟨i,hi⟩:=hp
  let W:=powerLaw m V q hq D h
  have E:(fun j=>stop (W j))=momStage D:=by funext j t;exact powerLaw_stage m V q hq D h j t
  have H:=revealedOrder_ge_mean W i
  rw [E,powerLaw_mean m V q hq D h i] at H
  exact hi.trans_le H

theorem horizonPower_retention_cont {n k:ℕ}(m V:Fin n→ℝ)(q:ℝ)(hq:0<q)(hp:∃ i,0<m i):
    ContinuousOn (momRetention:HorizonMomentData n k→ℝ) (powerAdmissible m V q):=
  momHidden_cont.continuousOn.div momRevealed_cont.continuousOn (fun D h=>(horizonPower_revealed_pos m V q hq hp D h).ne')

def horizonRetention {n:ℕ}(F:Fin n→ℝ→ℝ):ℝ:=hiddenOrder F/revealedOrder F

theorem horizon_moment_minimizer_exists {n:ℕ}(m V:Fin n→ℝ)(q:ℝ)(hq:0<q)
    (hm:∀ i,0≤m i)(hV:∀ i,(m i)^(q+1)≤V i)(hp:∃ i,0<m i):
    ∃ W:Fin n→Law (horizonPanelBound n+1),
      (∀ i,mu (W i)=m i) ∧ (∀ i,panelPowerMoment (W i) (q+1)≤V i) ∧
      ∀ Ω:Fin n→Type u,∀ (_:∀ i,MeasurableSpace (Ω i)),∀ P:∀ i,Measure (Ω i),
      ∀ (_:∀ i,IsProbabilityMeasure (P i)),∀ X:∀ i,Ω i→ℝ,
      (∀ i,Measurable (X i))→(∀ i,Integrable (X i) (P i))→(∀ i,∀ᵐ x ∂P i,0≤X i x)→
      (∀ i,Integrable (fun x=>X i x^(q+1)) (P i))→
      (∀ i,integralStage (P i) (X i) 0=m i)→(∀ i,(∫ x,X i x^(q+1) ∂P i)≤V i)→
      horizonRetention (fun i=>stop (W i))≤horizonRetention (fun i=>integralStage (P i) (X i)):=by
  let k:=horizonPanelBound n+1
  obtain ⟨D,hD,hmin⟩:=(powerAdmissible_compact (k:=k) m V q hq).exists_isMinOn
    (powerAdmissible_nonempty (k:=k) m V q hq (by omega) hm hV)
    (horizonPower_retention_cont (k:=k) m V q hq hp)
  let W:=powerLaw m V q hq D hD
  refine ⟨W,powerLaw_mean m V q hq D hD,powerLaw_budget m V q hq D hD,?_⟩
  intro Ω inst P prob X hX iX nX i2 mX bX
  letI:∀ i,MeasurableSpace (Ω i):=inst
  letI:∀ i,IsProbabilityMeasure (P i):=prob
  obtain ⟨Y,HY,B,H,R⟩:=integral_moment_horizon_exact_reduction Ω P X q hq hX iX nX i2
  let A:HorizonMomentData n k:=(fun i=>(Y i).p,fun i j=>(Y i).p j*(Y i).x j,fun i j=>(Y i).p j*(Y i).x j^(q+1))
  have hA:=powerLaw_admissible m V q hq Y (fun i=>(HY i).trans (mX i)) (fun i=>(B i).trans (bX i))
  have E:(fun i=>stop (W i))=momStage D:=by funext i t;exact powerLaw_stage m V q hq D hD i t
  have K:(fun i=>stop (Y i))=momStage A:=by
    funext i t
    unfold stop momStage A
    apply sum_congr rfl
    intro j hj
    exact mul_max_of_nonneg _ _ ((Y i).pp j)
  unfold horizonRetention
  rw [←H,←R,E,K]
  exact hmin hA

#print axioms momHidden_cont
#print axioms momRevealed_cont
#print axioms revealedOrder_ge_mean
#print axioms horizonPower_retention_cont
#print axioms horizon_moment_minimizer_exists
end
end OrderValue
