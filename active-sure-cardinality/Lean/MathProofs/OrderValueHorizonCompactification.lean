import MathProofs.OrderValueMomentHorizonRange
import Mathlib.Topology.Sequences
namespace OrderValue
open MeasureTheory Filter Topology Set Finset
noncomputable section
set_option maxHeartbeats 1500000

/-! Compactification with a separate mass and first-moment coordinate.
A zero-mass coordinate can retain a positive mean, recording mass escaping to infinity. -/
def horizonSize (n:ℕ):ℕ:=sharpPanelSize (horizonPanelBound n)

theorem horizonSize_pos (n:ℕ):0<horizonSize n:=by
  unfold horizonSize sharpPanelSize
  omega

def freeBox {n k:ℕ}(m:Fin n→ℝ):Set (HorizonMomentData n k):=momBox m (fun _=>0)
def freeConstraints {n k:ℕ}(m:Fin n→ℝ):Set (HorizonMomentData n k):=
  ⋂ i:Fin n,{D | momMass D i=1}∩{D | momMean D i=m i}
def freeAdmissible {n k:ℕ}(m:Fin n→ℝ):Set (HorizonMomentData n k):=freeBox m∩freeConstraints m

theorem free_compact {n k:ℕ}(m:Fin n→ℝ):IsCompact (freeAdmissible (k:=k) m):=by
  have K:IsCompact (freeBox (k:=k) m):=by
    unfold freeBox momBox
    exact (isCompact_univ_pi (fun _=>isCompact_univ_pi fun _=>isCompact_Icc)).prod
      ((isCompact_univ_pi (fun _=>isCompact_univ_pi fun _=>isCompact_Icc)).prod
        (isCompact_univ_pi (fun _=>isCompact_univ_pi fun _=>isCompact_Icc)))
  have C:IsClosed (freeConstraints (k:=k) m):=by
    unfold freeConstraints
    apply isClosed_iInter
    intro i
    exact (isClosed_eq (momMass_cont (k:=k) i) continuous_const).inter
      (isClosed_eq (momMean_cont (k:=k) i) continuous_const)
  exact K.inter_right C

theorem free_coords {n k:ℕ}{m:Fin n→ℝ}{D:HorizonMomentData n k}
    (h:D∈freeAdmissible m)(i:Fin n)(j:Fin k):
    (0≤D.1 i j ∧ D.1 i j≤1) ∧ (0≤D.2.1 i j ∧ D.2.1 i j≤m i) ∧ D.2.2 i j=0:=by
  exact ⟨h.1.1 i (mem_univ i) j (mem_univ j),h.1.2.1 i (mem_univ i) j (mem_univ j),
    le_antisymm (h.1.2.2 i (mem_univ i) j (mem_univ j)).2 (h.1.2.2 i (mem_univ i) j (mem_univ j)).1⟩

theorem free_sums {n k:ℕ}{m:Fin n→ℝ}{D:HorizonMomentData n k}
    (h:D∈freeAdmissible m)(i:Fin n):momMass D i=1 ∧ momMean D i=m i:=
  mem_iInter.mp h.2 i

def freeData {n k:ℕ}(W:Fin n→Law k):HorizonMomentData n k:=
  (fun i=>(W i).p,fun i j=>(W i).p j*(W i).x j,0)

theorem freeData_admissible {n k:ℕ}(m:Fin n→ℝ)(W:Fin n→Law k)(hm:∀ i,mu (W i)=m i):
    freeData W∈freeAdmissible m:=by
  refine ⟨?_,?_⟩
  · unfold freeBox momBox
    refine ⟨?_,?_,?_⟩
    · intro i hi j hj
      refine ⟨(W i).pp j,?_⟩
      have H: (W i).p j≤∑ l,(W i).p l:=single_le_sum (fun l _=>(W i).pp l) (mem_univ j)
      rwa [(W i).mass] at H
    · intro i hi j hj
      refine ⟨mul_nonneg ((W i).pp j) ((W i).xp j),?_⟩
      have H:(W i).p j*(W i).x j≤mu (W i):=single_le_sum (fun l _=>mul_nonneg ((W i).pp l) ((W i).xp l)) (mem_univ j)
      rwa [hm i] at H
    · intro i hi j hj
      simp [freeData]
  · apply mem_iInter.mpr
    intro i
    exact ⟨(W i).mass,hm i⟩

theorem freeData_stage {n k:ℕ}(W:Fin n→Law k):momStage (freeData W)=fun i=>stop (W i):=by
  funext i t
  unfold momStage stop
  apply sum_congr rfl
  intro j hj
  exact (mul_max_of_nonneg _ _ ((W i).pp j)).symm

/-- Fixed cardinality sharp compression, by padding the finite threshold list. -/
theorem integral_horizon_fixed_reduction {n:ℕ}
    (Ω:Fin n→Type*) [∀ i,MeasurableSpace (Ω i)]
    (P:∀ i,Measure (Ω i)) [∀ i,IsProbabilityMeasure (P i)]
    (X:∀ i,Ω i→ℝ) (hx:∀ i,Measurable (X i)) (ix:∀ i,Integrable (X i) (P i))
    (px:∀ i,∀ᵐ x ∂P i,0≤X i x):
    let F (i:Fin n):=integralStage (P i) (X i)
    ∃ Y:Fin n→Law (horizonSize n),
      (∀ i,mu (Y i)=F i 0) ∧
      hiddenOrder (fun i=>stop (Y i))=hiddenOrder F ∧
      revealedOrder (fun i=>stop (Y i))=revealedOrder F:=by
  classical
  dsimp only
  let F (i:Fin n):=integralStage (P i) (X i)
  let L(i:Fin n):=(horizonPanel F i).toList
  have B (i:Fin n):(L i).length≤horizonPanelBound n:=by
    simpa [L] using horizon_panel_card F i
  let t (i:Fin n)(j:Fin (horizonPanelBound n)):ℝ:=
    if h:j.val<(L i).length then (L i).get ⟨j.val,h⟩ else 0
  choose Y E H using fun i=>integral_stage_sharp_any_panel_ae (P i) (X i)
    (hx i) (ix i) (px i) (t i)
  let G(i:Fin n):=stop (Y i)
  have C (i:Fin n):G i 0=F i 0:=(stop_zero_eq (Y i)).trans (E i)
  have A (i:Fin n)(u:ℝ)(hu:u∈horizonPanel F i):G i u=F i u:=by
    have hu':u∈L i:=by simpa [L] using hu
    obtain ⟨j,hj⟩:=List.mem_iff_get.1 hu'
    let j':Fin (horizonPanelBound n):=⟨j.val,lt_of_lt_of_le j.isLt (B i)⟩
    have T:t i j'=u:=by
      unfold t
      simp only [j',j.isLt,dif_pos]
      exact hj
    simpa only [T] using H i j'
  have V:=order_values_eq_of_horizonPanel F G C A
  exact ⟨Y,E,V.1,V.2⟩

def freeCurve {n k:ℕ}(D:HorizonMomentData n k)(e:ℝ):HorizonMomentData n k:=
  (fun i j=>(1-e)*D.1 i j+e/(k:ℝ),D.2)

theorem freeCurve_zero {n k:ℕ}(D:HorizonMomentData n k):freeCurve D 0=D:=by
  unfold freeCurve
  congr
  funext i j
  ring

theorem freeCurve_cont {n k:ℕ}(D:HorizonMomentData n k):Continuous (freeCurve D):=by
  unfold freeCurve
  fun_prop

theorem freeCurve_mass {n k:ℕ}{m:Fin n→ℝ}{D:HorizonMomentData n k}
    (h:D∈freeAdmissible m)(hk:0<k)(e:ℝ)(i:Fin n):momMass (freeCurve D e) i=1:=by
  have K:(k:ℝ)≠0:=by exact_mod_cast hk.ne'
  unfold momMass freeCurve
  simp only
  rw [sum_add_distrib,←mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have H:= (free_sums h i).1
  unfold momMass at H
  rw [H]
  field_simp

theorem freeCurve_positive {n k:ℕ}{m:Fin n→ℝ}{D:HorizonMomentData n k}
    (h:D∈freeAdmissible m)(hk:0<k){e:ℝ}(he:0<e)(he':e≤1)(i:Fin n)(j:Fin k):
    0<(freeCurve D e).1 i j:=by
  change 0<(1-e)*D.1 i j+e/(k:ℝ)
  have K:(0:ℝ)<k:=by exact_mod_cast hk
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr he') (free_coords h i j).1.1) (div_pos he K)

def freeRealLaw {n k:ℕ}{m:Fin n→ℝ}{D:HorizonMomentData n k}
    (h:D∈freeAdmissible m)(hk:0<k){e:ℝ}(he:0<e)(he':e≤1)(i:Fin n):Law k where
  p:=(freeCurve D e).1 i
  x:=fun j=>D.2.1 i j/(freeCurve D e).1 i j
  pp:=fun j=>(freeCurve_positive h hk he he' i j).le
  xp:=fun j=>div_nonneg (free_coords h i j).2.1.1 (freeCurve_positive h hk he he' i j).le
  mass:=freeCurve_mass h hk e i

theorem freeRealLaw_mean {n k:ℕ}{m:Fin n→ℝ}{D:HorizonMomentData n k}
    (h:D∈freeAdmissible m)(hk:0<k){e:ℝ}(he:0<e)(he':e≤1)(i:Fin n):
    mu (freeRealLaw h hk he he' i)=m i:=by
  unfold mu
  simp only [freeRealLaw]
  rw [show (∑ j,(freeCurve D e).1 i j*(D.2.1 i j/(freeCurve D e).1 i j))=momMean D i by
    unfold momMean
    apply sum_congr rfl
    intro j hj
    field_simp [(freeCurve_positive h hk he he' i j).ne']]
  exact (free_sums h i).2

theorem freeRealLaw_stage {n k:ℕ}{m:Fin n→ℝ}{D:HorizonMomentData n k}
    (h:D∈freeAdmissible m)(hk:0<k){e:ℝ}(he:0<e)(he':e≤1):
    (fun i=>stop (freeRealLaw h hk he he' i))=momStage (freeCurve D e):=by
  funext i t
  unfold stop momStage
  apply sum_congr rfl
  intro j hj
  change (freeCurve D e).1 i j*max (D.2.1 i j/(freeCurve D e).1 i j) t=max (D.2.1 i j) ((freeCurve D e).1 i j*t)
  rw [mul_max_of_nonneg _ _ (freeCurve_positive h hk he he' i j).le]
  congr 1
  field_simp [(freeCurve_positive h hk he he' i j).ne']

theorem freeRealLaw_bound {n k:ℕ}{m:Fin n→ℝ}{D:HorizonMomentData n k}
    (h:D∈freeAdmissible m)(hk:0<k){e:ℝ}(he:0<e)(he':e≤1)(i:Fin n)(j:Fin k):
    (freeRealLaw h hk he he' i).x j≤(k:ℝ)*m i/e:=by
  have K:(0:ℝ)<k:=by exact_mod_cast hk
  have P:=freeCurve_positive h hk he he' i j
  have B:e/(k:ℝ)≤(freeCurve D e).1 i j:=by
    change e/(k:ℝ)≤(1-e)*D.1 i j+e/(k:ℝ)
    have H:=mul_nonneg (sub_nonneg.mpr he') (free_coords h i j).1.1
    linarith
  obtain ⟨m0,m1⟩:=(free_coords h i j).2.1
  change D.2.1 i j/(freeCurve D e).1 i j≤(k:ℝ)*m i/e
  calc
    _ ≤ m i/(freeCurve D e).1 i j:=div_le_div_of_nonneg_right m1 P.le
    _ ≤ m i/(e/(k:ℝ)):=div_le_div_of_nonneg_left (m0.trans m1) (div_pos he K) B
    _ = _ := by field_simp; ring

#print axioms free_compact
#print axioms integral_horizon_fixed_reduction
#print axioms freeRealLaw_mean
#print axioms freeRealLaw_stage
#print axioms freeRealLaw_bound
end
end OrderValue
