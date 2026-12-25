import MathProofs.OrderValueHorizonCompactification
namespace OrderValue
open MeasureTheory Filter Topology Set Finset
noncomputable section
set_option maxHeartbeats 1500000

def horizonPairs {n:ℕ}(m:Fin n→ℝ):Set (ℝ×ℝ):=
  {y | ∃ (P:Fin n→Measure ℝ)(X:Fin n→ℝ→ℝ),
    (∀ i,IsProbabilityMeasure (P i)) ∧ (∀ i,Measurable (X i)) ∧
    (∀ i,Integrable (X i) (P i)) ∧ (∀ i,∀ᵐ x ∂P i,0≤X i x) ∧
    (∀ i,integralStage (P i) (X i) 0=m i) ∧
    (hiddenOrder (fun i=>integralStage (P i) (X i)),revealedOrder (fun i=>integralStage (P i) (X i)))=y}

def finiteHorizonPairs {n:ℕ}(m:Fin n→ℝ):Set (ℝ×ℝ):=
  {y | ∃ W:Fin n→Law (horizonSize n),(∀ i,mu (W i)=m i) ∧
    (hiddenOrder (fun i=>stop (W i)),revealedOrder (fun i=>stop (W i)))=y}

theorem horizonPairs_exact {n:ℕ}(m:Fin n→ℝ):horizonPairs m=finiteHorizonPairs m:=by
  ext y
  constructor
  · rintro ⟨P,X,prob,hX,iX,nX,mX,rfl⟩
    letI : ∀ i,IsProbabilityMeasure (P i):=prob
    obtain ⟨W,M,H,R⟩:=integral_horizon_fixed_reduction (fun _=>ℝ) P X hX iX nX
    exact ⟨W,fun i=>(M i).trans (mX i),by rw [H,R]⟩
  · rintro ⟨W,M,rfl⟩
    let P(i:Fin n):=atomicMeasure (W i)
    let X(_:Fin n):ℝ→ℝ:=nonnegId
    have stages:(fun i=>integralStage (P i) (X i))=fun i=>stop (W i):=by
      funext i
      exact atomic_nonnegId_stage (W i)
    refine ⟨P,X,fun i=>atomicProbability (W i),fun _=>measurable_id.max measurable_const,
      fun i=>integrable_atomic (W i) _,fun _=>Eventually.of_forall (fun x=>le_max_right x 0),?_,?_⟩
    · intro i
      rw [show integralStage (P i) (X i) 0=stop (W i) 0 from congrFun (atomic_nonnegId_stage (W i)) 0,stop_zero_eq]
      exact M i
    · rw [stages]

def freeValues {n k:ℕ}(D:HorizonMomentData n k):ℝ×ℝ:=(momHidden D,momRevealed D)

theorem freeValues_cont {n k:ℕ}:Continuous (freeValues:HorizonMomentData n k→ℝ×ℝ):=
  momHidden_cont.prodMk momRevealed_cont

theorem finitePairs_subset_free {n:ℕ}(m:Fin n→ℝ):
    finiteHorizonPairs m⊆freeValues '' freeAdmissible (k:=horizonSize n) m:=by
  rintro y ⟨W,M,rfl⟩
  refine ⟨freeData W,freeData_admissible m W M,?_⟩
  unfold freeValues momHidden momRevealed
  rw [freeData_stage]

def approximationParam (r:ℕ):ℝ:=1/((r:ℝ)+1)
theorem approximationParam_pos (r:ℕ):0<approximationParam r:=by unfold approximationParam; positivity
theorem approximationParam_le_one (r:ℕ):approximationParam r≤1:=by
  unfold approximationParam
  exact (div_le_one (by positivity : 0<(r:ℝ)+1)).2 (by linarith [Nat.cast_nonneg (α:=ℝ) r])
theorem approximationParam_tendsto:Tendsto approximationParam atTop (𝓝 0):=
  tendsto_one_div_add_atTop_nhds_zero_nat

theorem freeValue_approximation {n:ℕ}(m:Fin n→ℝ)(D:HorizonMomentData n (horizonSize n))
    (h:D∈freeAdmissible m):
    ∃ W:ℕ→Fin n→Law (horizonSize n),
      (∀ r i,mu (W r i)=m i) ∧
      (∀ r i j,(W r i).x j≤(horizonSize n:ℝ)*m i/approximationParam r) ∧
      Tendsto (fun r=>(hiddenOrder (fun i=>stop (W r i)),revealedOrder (fun i=>stop (W r i)))) atTop (𝓝 (freeValues D)):=by
  let W (r:ℕ):=freeRealLaw h (horizonSize_pos n) (approximationParam_pos r) (approximationParam_le_one r)
  refine ⟨W,fun r i=>freeRealLaw_mean h (horizonSize_pos n) _ _ _,?_ ,?_⟩
  · intro r i j
    exact freeRealLaw_bound h (horizonSize_pos n) _ _ _ _
  · have T:Tendsto (freeCurve D ∘ approximationParam) atTop (𝓝 D):=by
      have := (freeCurve_cont D).continuousAt.tendsto.comp approximationParam_tendsto
      simpa only [freeCurve_zero] using this
    have H:=freeValues_cont.continuousAt.tendsto.comp T
    convert H using 1
    funext r
    simp only [Function.comp_apply,W,freeRealLaw_stage,freeValues,momHidden,momRevealed]

/-- Every point of the compactified coordinate image is a limit of
actual bounded, independent finite-offer models with exactly the prescribed means.
Conversely no other limit points are possible. -/
theorem horizonPairs_closure_eq {n:ℕ}(m:Fin n→ℝ):
    closure (horizonPairs m)=freeValues '' freeAdmissible (k:=horizonSize n) m:=by
  rw [horizonPairs_exact]
  apply subset_antisymm
  · exact closure_minimal (finitePairs_subset_free m) ((free_compact m).image freeValues_cont).isClosed
  · rintro y ⟨D,hD,rfl⟩
    obtain ⟨W,M,B,T⟩:=freeValue_approximation m D hD
    exact mem_closure_of_tendsto T (Eventually.of_forall (fun r=>⟨W r,M r,rfl⟩))

theorem horizonPairs_closure_compact {n:ℕ}(m:Fin n→ℝ):IsCompact (closure (horizonPairs m)):=by
  rw [horizonPairs_closure_eq]
  exact (free_compact m).image freeValues_cont

theorem freeStage_ge_mean {n k:ℕ}{m:Fin n→ℝ}{D:HorizonMomentData n k}
    (h:D∈freeAdmissible m)(i:Fin n)(t:ℝ):m i≤momStage D i t:=by
  rw [←(free_sums h i).2]
  exact sum_le_sum (fun j _=>le_max_left _ _)
theorem freeStage_ge_level {n k:ℕ}{m:Fin n→ℝ}{D:HorizonMomentData n k}
    (h:D∈freeAdmissible m)(i:Fin n)(t:ℝ):t≤momStage D i t:=by
  unfold momStage
  calc
    t = ∑ j,D.1 i j*t:=by
      rw [←sum_mul,show (∑ j,D.1 i j)=1 from (free_sums h i).1]; simp
    _ ≤ _ := sum_le_sum (fun j _=>le_max_right _ _)
theorem freeRevealedStage_ge_mean {n k:ℕ}{m:Fin n→ℝ}{D:HorizonMomentData n k}
    (h:D∈freeAdmissible m)(L:List (Fin n))(i:Fin n)(hi:i∈L):m i≤revealedStage (momStage D) L:=by
  induction L with
  | nil=>simp at hi
  | cons j L ih=>
    simp only [revealedStage]
    rcases List.mem_cons.mp hi with rfl|a
    · exact freeStage_ge_mean h _ _
    · exact (ih a).trans (freeStage_ge_level h _ _)

theorem freeRevealed_ge_mean {n k:ℕ}{m:Fin n→ℝ}{D:HorizonMomentData n k}
    (h:D∈freeAdmissible m)(i:Fin n):m i≤momRevealed D:=by
  unfold momRevealed revealedOrder
  let L:=((Finset.univ:Finset (Fin n)).toList.permutations)
  have H (l:List (Fin n))(hl:l∈L):m i≤revealedStage (momStage D) l:=by
    have HP:=List.mem_permutations.mp hl
    have A:i∈l:=HP.mem_iff.mpr (by simp)
    exact freeRevealedStage_ge_mean h l i A
  have S (L':List (List (Fin n))) (h:∀ l∈L',m i≤revealedStage (momStage D) l):
      m i*(L'.length:ℝ)≤(L'.map (revealedStage (momStage D))).sum:=by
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

theorem freeRetention_cont {n k:ℕ}{m:Fin n→ℝ}(hp:∃ i,0<m i):
    ContinuousOn (momRetention:HorizonMomentData n k→ℝ) (freeAdmissible m):=
  momHidden_cont.continuousOn.div momRevealed_cont.continuousOn
    (fun D h=>let ⟨i,hi⟩:=hp; (hi.trans_le (freeRevealed_ge_mean h i)).ne')

theorem free_nonempty {n k:ℕ}(m:Fin n→ℝ)(hk:0<k)(hm:∀ i,0≤m i):
    (freeAdmissible (k:=k) m).Nonempty:=by
  let W (i:Fin n):Law k :=
    { p := fun _ => 1/(k:ℝ)
      x := fun _ => m i
      pp := fun _ => by positivity
      xp := fun _ => hm i
      mass := by simp [show (k:ℝ)≠0 by exact_mod_cast hk.ne'] }
  have M(i:Fin n):mu (W i)=m i:=by
    unfold mu W
    simp [Finset.sum_const,nsmul_eq_mul] <;> field_simp [show (k:ℝ)≠0 by exact_mod_cast hk.ne']
  exact ⟨freeData W,freeData_admissible m W M⟩

theorem free_minimum {n:ℕ}(m:Fin n→ℝ)(hm:∀ i,0≤m i)(hp:∃ i,0<m i):
    ∃ D∈freeAdmissible (k:=horizonSize n) m,∀ D'∈freeAdmissible (k:=horizonSize n) m,momRetention D≤momRetention D':=
  (free_compact m).exists_isMinOn (free_nonempty m (horizonSize_pos n) hm) (freeRetention_cont hp)

/-- The noncompact original domain is exactly the portion of the
compactified parameter set with no first moment assigned to zero mass. -/
def noEscapedMoment {n k:ℕ}(D:HorizonMomentData n k):Prop:=
  ∀ i j,D.1 i j=0→D.2.1 i j=0

theorem freeData_noEscape {n k:ℕ}(W:Fin n→Law k):noEscapedMoment (freeData W):=by
  intro i j h
  change (W i).p j=0 at h
  simp [freeData,h]

def realizedFreeLaw {n k:ℕ}{m:Fin n→ℝ}{D:HorizonMomentData n k}
    (h:D∈freeAdmissible m)(i:Fin n):Law k where
  p:=D.1 i
  x:=fun j=>D.2.1 i j/D.1 i j
  pp:=fun j=>(free_coords h i j).1.1
  xp:=fun j=>div_nonneg (free_coords h i j).2.1.1 (free_coords h i j).1.1
  mass:=(free_sums h i).1

theorem realizedFreeLaw_weight {n k:ℕ}{m:Fin n→ℝ}{D:HorizonMomentData n k}
    (h:D∈freeAdmissible m)(he:noEscapedMoment D)(i:Fin n)(j:Fin k):
    D.1 i j*(realizedFreeLaw h i).x j=D.2.1 i j:=by
  change D.1 i j*(D.2.1 i j/D.1 i j)=D.2.1 i j
  by_cases P:D.1 i j=0
  · rw [P,zero_mul,he i j P]
  · field_simp [P]

theorem realizedFreeLaw_mean {n k:ℕ}{m:Fin n→ℝ}{D:HorizonMomentData n k}
    (h:D∈freeAdmissible m)(he:noEscapedMoment D)(i:Fin n):mu (realizedFreeLaw h i)=m i:=by
  unfold mu
  change (∑ j,D.1 i j*(realizedFreeLaw h i).x j)=m i
  simp only [realizedFreeLaw_weight h he]
  exact (free_sums h i).2

theorem realizedFreeLaw_stage {n k:ℕ}{m:Fin n→ℝ}{D:HorizonMomentData n k}
    (h:D∈freeAdmissible m)(he:noEscapedMoment D):
    (fun i=>stop (realizedFreeLaw h i))=momStage D:=by
  funext i t
  unfold stop momStage
  apply sum_congr rfl
  intro j hj
  change D.1 i j*max ((realizedFreeLaw h i).x j) t=max (D.2.1 i j) (D.1 i j*t)
  rw [mul_max_of_nonneg _ _ (free_coords h i j).1.1,realizedFreeLaw_weight h he]

theorem horizonPairs_exact_noEscape {n:ℕ}(m:Fin n→ℝ):
    horizonPairs m=freeValues '' {D:HorizonMomentData n (horizonSize n) | D∈freeAdmissible m ∧ noEscapedMoment D}:=by
  rw [horizonPairs_exact]
  ext y
  constructor
  · rintro ⟨W,M,rfl⟩
    refine ⟨freeData W,⟨freeData_admissible m W M,freeData_noEscape W⟩,?_⟩
    unfold freeValues momHidden momRevealed
    rw [freeData_stage]
  · rintro ⟨D,⟨h,he⟩,rfl⟩
    refine ⟨realizedFreeLaw h,fun i=>realizedFreeLaw_mean h he i,?_⟩
    rw [realizedFreeLaw_stage h he]
    rfl

/-- All fixed-mean unrestricted retention problems have a compactified
minimizer and an explicit finite-law sequence at the same means approaching it.
An ordinary minimizer exists precisely when some compactified minimizer
has no positive first-moment coordinate at zero mass. -/
theorem free_minimum_infimum {n:ℕ}(m:Fin n→ℝ)(hm:∀ i,0≤m i)(hp:∃ i,0<m i):
    ∃ D∈freeAdmissible (k:=horizonSize n) m,
      (∀ y∈horizonPairs m,momRetention D≤y.1/y.2) ∧
      (∀ c:ℝ,(∀ y∈horizonPairs m,c≤y.1/y.2)→c≤momRetention D) ∧
      ∃ W:ℕ→Fin n→Law (horizonSize n),
        (∀ r i,mu (W r i)=m i) ∧
        Tendsto (fun r=>horizonRetention (fun i=>stop (W r i))) atTop (𝓝 (momRetention D)):=by
  obtain ⟨D,hD,H⟩:=free_minimum m hm hp
  obtain ⟨i,hi⟩:=hp
  have P:0<momRevealed D:=hi.trans_le (freeRevealed_ge_mean hD i)
  obtain ⟨W,M,B,T⟩:=freeValue_approximation m D hD
  have tr:Tendsto (fun r=>horizonRetention (fun i=>stop (W r i))) atTop (𝓝 (momRetention D)):=by
    have TF:Tendsto (fun r=>hiddenOrder (fun i=>stop (W r i))) atTop (𝓝 (momHidden D)):=continuous_fst.continuousAt.tendsto.comp T
    have TR:Tendsto (fun r=>revealedOrder (fun i=>stop (W r i))) atTop (𝓝 (momRevealed D)):=continuous_snd.continuousAt.tendsto.comp T
    exact TF.div TR P.ne'
  refine ⟨D,hD,?_,?_,W,M,tr⟩
  · intro y hy
    rw [horizonPairs_exact_noEscape] at hy
    obtain ⟨D',⟨h',_⟩,rfl⟩:=hy
    exact H D' h'
  · intro c hc
    apply le_of_tendsto_of_tendsto' tendsto_const_nhds tr
    intro r
    have A:(hiddenOrder (fun i=>stop (W r i)),revealedOrder (fun i=>stop (W r i)))∈horizonPairs m:=by
      rw [horizonPairs_exact]
      exact ⟨W r,M r,rfl⟩
    exact hc _ A

theorem free_minimum_attainment_iff {n:ℕ}(m:Fin n→ℝ)(hm:∀ i,0≤m i)(hp:∃ i,0<m i):
    (∃ y∈horizonPairs m,∀ z∈horizonPairs m,y.1/y.2≤z.1/z.2) ↔
    (∃ D∈freeAdmissible (k:=horizonSize n) m,noEscapedMoment D ∧
      ∀ D'∈freeAdmissible (k:=horizonSize n) m,momRetention D≤momRetention D'):=by
  obtain ⟨D0,h0,lower,greatest,seq⟩:=free_minimum_infimum m hm hp
  constructor
  · rintro ⟨y,hy,H⟩
    have E:=hy
    rw [horizonPairs_exact_noEscape] at E
    obtain ⟨D,⟨h,he⟩,rfl⟩:=E
    refine ⟨D,h,he,?_⟩
    intro D' h'
    have V:momRetention D≤momRetention D0:=greatest _ H
    obtain ⟨W,M,B,T⟩:=freeValue_approximation m D' h'
    obtain ⟨i,hi⟩:=hp
    have P:0<momRevealed D':=hi.trans_le (freeRevealed_ge_mean h' i)
    have TF:Tendsto (fun r=>hiddenOrder (fun i=>stop (W r i))) atTop (𝓝 (momHidden D')):=continuous_fst.continuousAt.tendsto.comp T
    have TR:Tendsto (fun r=>revealedOrder (fun i=>stop (W r i))) atTop (𝓝 (momRevealed D')):=continuous_snd.continuousAt.tendsto.comp T
    have tr:Tendsto (fun r=>horizonRetention (fun i=>stop (W r i))) atTop (𝓝 (momRetention D')):=TF.div TR P.ne'
    apply le_of_tendsto_of_tendsto' tendsto_const_nhds tr
    intro r
    have A:(hiddenOrder (fun j=>stop (W r j)),revealedOrder (fun j=>stop (W r j)))∈horizonPairs m:=by
      rw [horizonPairs_exact]
      exact ⟨W r,M r,rfl⟩
    exact H _ A
  · rintro ⟨D,h,he,H⟩
    refine ⟨freeValues D,?_,?_⟩
    · rw [horizonPairs_exact_noEscape]
      exact ⟨D,⟨h,he⟩,rfl⟩
    · intro z hz
      exact (H D0 h0).trans (lower z hz)

#print axioms horizonPairs_exact_noEscape
#print axioms free_minimum_infimum
#print axioms free_minimum_attainment_iff
#print axioms horizonPairs_exact
#print axioms freeValue_approximation
#print axioms horizonPairs_closure_eq
#print axioms horizonPairs_closure_compact
#print axioms free_minimum
end
end OrderValue
