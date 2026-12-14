import MathProofs.SequentialDyadicCoarseMaterialized

/-! Sound scale-specific arithmetic caches without checking every guard:
analytic bounds justify clipping exponential inputs before evaluation. -/
open Set
namespace MathProofs.SequentialRobustLearning
open DyadicBox
set_option maxRecDepth 8192
set_option maxHeartbeats 850000

namespace DyadicBox

def clamp256 (A : DyadicBox) : DyadicBox :=
  ⟨max (-(256*scale)) A.lo,min (256*scale) A.hi⟩

def expTotal (A : DyadicBox) : DyadicBox := A.clamp256.exp

theorem holds_expTotal {A : DyadicBox} {x : ℝ} (h : A.Holds x) (hx : |x| ≤ 256) :
    A.expTotal.Holds (Real.exp x) := by
  let C := A.clamp256
  have hX := abs_le.mp hx
  have hl := (div_le_iff₀ scaleR_pos).mp h.1
  have hh := (le_div_iff₀ scaleR_pos).mp h.2
  have h₁ := mul_le_mul_of_nonneg_right hX.1 scaleR_pos.le
  have h₂ := mul_le_mul_of_nonneg_right hX.2 scaleR_pos.le
  have hC : C.Holds x := by
    apply holds_of_scaled_bounds
    · change ((max (-(256*scale)) A.lo : ℤ):ℝ) ≤ _
      rw [Int.cast_max,max_le_iff]
      exact ⟨by push_cast; linarith only [h₁],hl⟩
    · change _ ≤ ((min (256*scale) A.hi : ℤ):ℝ)
      rw [Int.cast_min,le_min_iff]
      exact ⟨by push_cast; exact h₂,hh⟩
  have hLo : -(256:ℝ) ≤ C.lower := by
    apply (le_div_iff₀ scaleR_pos).mpr
    have H : -((256:ℤ)*scale) ≤ C.lo := le_max_left _ _
    have H' : ((-((256:ℤ)*scale):ℤ):ℝ) ≤ (C.lo:ℝ) := Int.cast_le.mpr H
    push_cast at H'
    linarith only [H']
  have hHi : C.upper ≤ 256 := by
    apply (div_le_iff₀ scaleR_pos).mpr
    have H : C.hi ≤ (256:ℤ)*scale := min_le_left _ _
    exact_mod_cast H
  exact holds_exp hC (abs_le.mpr ⟨hLo,hC.1.trans hX.2⟩)
    (abs_le.mpr ⟨hX.1.trans hC.2,hHi⟩)
end DyadicBox

private theorem nodeOffset_mem_unit (p : PanelOffset) : (nodeOffsetQ p : ℝ) ∈ Icc 0 1 := by
  have h : (if p.2 then positivePanelNode p.1 else -positivePanelNode p.1) ∈ Icc (-1:ℝ) 1 := by
    split
    · exact positivePanelNode_mem _
    · exact negativePanelNode_mem _
  have hE : (nodeOffsetQ p : ℝ) = (1+(if p.2 then positivePanelNode p.1 else -positivePanelNode p.1))/2 := by
    rcases p with ⟨j,t⟩
    cases t <;> simp [nodeOffsetQ,positivePanelNode]
  rw [hE]
  exact ⟨by linarith only [h.1],by linarith only [h.2]⟩

private theorem abs_phaseScale_coarse {c : ℝ} (hc : |c| ≤ 9/4) :
    |phaseScaleN 36 35 c| ≤ 1 := by
  unfold phaseScaleN
  rw [abs_div,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ (36:ℕ)*(35:ℕ)),
    abs_of_nonneg (by norm_num : (0:ℝ) ≤ 14)]
  norm_num
  linarith only [hc]

def totalCoarsePhase (C : DyadicBox) : GridExpLookupN 36 35 :=
  let V := gridScaleN 36 35 C
  let E := cacheFin (fun j : Fin 36 ↦ (V.mul (castNatBox j)).expTotal)
  let L := cacheOffset (fun β ↦ (V.mul (ratBox (nodeOffsetQ β))).expTotal)
  { coarse := cacheFin fun j ↦ cacheFin fun k ↦ (E j).powFuel k 7
    timeToOffset := cacheFin fun j ↦ cacheOffset fun β ↦ (L β).powFuel j 7
    observationToOffset := cacheFin fun k ↦ cacheOffset fun α ↦ (L α).powFuel k 7
    offsets := cacheOffset fun α ↦ cacheOffset fun β ↦
      ((V.mul (ratBox (nodeOffsetQ α))).mul (ratBox (nodeOffsetQ β))).expTotal }

theorem totalCoarsePhase_valid {C : DyadicBox} {c : ℝ} (hc : C.Holds c) (hc' : |c| ≤ 9/4) :
    (totalCoarsePhase C).Valid c := by
  let V := gridScaleN 36 35 C
  let v := phaseScaleN 36 35 c
  have hV : V.Holds v := gridScaleN_sound (by decide) (by decide) hc
  have hv : |v| ≤ 1 := abs_phaseScale_coarse hc'
  have hα (p : PanelOffset) : |(nodeOffsetQ p : ℝ)| ≤ 1 := by
    have h := nodeOffset_mem_unit p
    exact abs_le.mpr ⟨(by norm_num : (-1:ℝ) ≤ 0).trans h.1,h.2⟩
  have ho (p : PanelOffset) :
      ((V.mul (ratBox (nodeOffsetQ p))).expTotal).Holds (Real.exp (v*nodeOffsetQ p)) := by
    apply holds_expTotal (holds_mul hV (holds_ratBox _))
    rw [abs_mul]
    exact (mul_le_mul hv (hα p) (abs_nonneg _) zero_le_one).trans (by norm_num)
  have hn (j : Fin 36) : ((V.mul (castNatBox j)).expTotal).Holds (Real.exp (v*(j:ℕ))) := by
    apply holds_expTotal (holds_mul hV (holds_castNatBox j))
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (j:ℕ) : 0 ≤ ((j:ℕ):ℝ))]
    have h₀ : ((j:ℕ):ℝ) ≤ 36 := by exact_mod_cast Nat.le_of_lt j.isLt
    exact (mul_le_mul hv h₀ (Nat.cast_nonneg _) zero_le_one).trans (by norm_num)
  have hp (α β : PanelOffset) :
      (((V.mul (ratBox (nodeOffsetQ α))).mul (ratBox (nodeOffsetQ β))).expTotal).Holds
        (Real.exp (v*nodeOffsetQ α*nodeOffsetQ β)) := by
    apply holds_expTotal (holds_mul (holds_mul hV (holds_ratBox _)) (holds_ratBox _))
    rw [abs_mul,abs_mul]
    exact (mul_le_mul (mul_le_mul hv (hα α) (abs_nonneg _) zero_le_one)
      (hα β) (abs_nonneg _) (by norm_num)).trans (by norm_num)
  exact ⟨fun j k ↦ by
    simpa [V,v,totalCoarsePhase] using holds_powFuel (hn j) k 7 (by omega),
    fun j β ↦ by
      simpa [V,v,totalCoarsePhase] using holds_powFuel (ho β) j 7 (by omega),
    fun k α ↦ by
      simpa [V,v,totalCoarsePhase] using holds_powFuel (ho α) k 7 (by omega),
    fun α β ↦ by simpa [V,v,totalCoarsePhase] using hp α β⟩

private theorem coarseTime_mem (p : CoarseTimeNode) : coarseTime p ∈ Icc (0:ℝ) 1 := by
  exact panelNode_mem zero_le_one (by decide : 0 < 36) p.1.isLt
    (show (if p.2.2 then positivePanelNode p.2.1 else -positivePanelNode p.2.1) ∈ Icc (-1:ℝ) 1 by
      split
      · exact positivePanelNode_mem _
      · exact negativePanelNode_mem _)

private theorem coarseObs_mem (q : CoarseObsNode) : coarseObs q ∈ Icc (0:ℝ) 14 := by
  exact panelNode_mem (by norm_num : (0:ℝ) ≤ 14) (by decide : 0 < 35) q.1.isLt
    (show (if q.2.2 then positivePanelNode q.2.1 else -positivePanelNode q.2.1) ∈ Icc (-1:ℝ) 1 by
      split
      · exact positivePanelNode_mem _
      · exact negativePanelNode_mem _)

def totalCoarseTime (B W : DyadicBox) (p : CoarseTimeNode) : DyadicBox :=
  let X := B.mul (coarseTimeBox p)
  let K := ((integer 1).sub W).divPos W
  K.mul (((X.mul X).divInt 2).expTotal)

def totalCoarseObs (q : CoarseObsNode) : DyadicBox :=
  let X := coarseObsBox q
  (coarseObsWeightBox q).mul
    (gaussianNormBox.mul (((X.mul X).neg.divInt 2).expTotal))

theorem totalCoarseTime_sound {B W : DyadicBox} {b w : ℝ}
    (hb : B.Holds b) (hw : W.Holds w) (hb' : |b| ≤ 9/4) (hW : 0 < W.lo) (p : CoarseTimeNode) :
    (totalCoarseTime B W p).Holds (zeroK b w (coarseTime p)) := by
  have hU := coarseTime_mem p
  have hu : (coarseTimeBox p).Holds (coarseTime p) := by
    simpa [coarseTime,coarseTimeBox,quadNodeQ_cast] using holds_ratBox (quadNodeQ 0 1 36 p)
  have hX := holds_mul hb hu
  have h := holds_divInt (holds_mul hX hX) (d := 2) (by decide)
  have he : |(b*coarseTime p)*(b*coarseTime p)/((2:ℤ):ℝ)| ≤ 256 := by
    have hp : |b*coarseTime p| ≤ 9/4 := by
      rw [abs_mul,abs_of_nonneg hU.1]
      exact (mul_le_mul hb' hU.2 hU.1 (by norm_num)).trans (by norm_num)
    norm_num
    rw [abs_div,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    have hq := mul_le_mul hp hp (abs_nonneg _) (by norm_num)
    linarith only [hq]
  have ht := holds_expTotal h he
  have hT : (((B.mul (coarseTimeBox p)).mul (B.mul (coarseTimeBox p))).divInt 2).expTotal.Holds
      (Real.exp (b^2*(coarseTime p)^2/2)) := by
    convert ht using 2
    · push_cast
      ring
  have h1 : (integer 1).Holds (1:ℝ) := by simpa using holds_integer 1
  exact holds_mul (holds_divPos (holds_sub h1 hw) hw hW) hT

theorem totalCoarseObs_sound (q : CoarseObsNode) :
    (totalCoarseObs q).Holds (compositeWeight 0 14 35 q * phi (coarseObs q)) := by
  have hz := coarseObs_mem q
  have hZ : (coarseObsBox q).Holds (coarseObs q) := by
    simpa [coarseObs,coarseObsBox,quadNodeQ_cast] using holds_ratBox (quadNodeQ 0 14 35 q)
  have hW : (coarseObsWeightBox q).Holds (compositeWeight 0 14 35 q) := by
    simpa [coarseObsWeightBox,quadWeightQ_cast] using holds_ratBox (quadWeightQ 0 14 35 q)
  have h := holds_divInt (holds_neg (holds_mul hZ hZ)) (d := 2) (by decide)
  have he : |-(coarseObs q*coarseObs q)/((2:ℤ):ℝ)| ≤ 256 := by
    norm_num
    rw [abs_div,abs_neg,abs_mul,abs_of_nonneg hz.1,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    have hq := mul_le_mul hz.2 hz.2 hz.1 (by norm_num : (0:ℝ) ≤ 14)
    linarith only [hq]
  have hP := holds_mul holds_gaussianNormBox (holds_expTotal h he)
  have hφ : ((gaussianNormBox).mul (((coarseObsBox q).mul (coarseObsBox q)).neg.divInt 2).expTotal).Holds
      (phi (coarseObs q)) := by
    simpa only [phi,Int.cast_ofNat,pow_two,div_eq_mul_inv,mul_comm] using hP
  exact holds_mul hW hφ

def totalCoarseZero (B W : DyadicBox) : ZeroCoarseLookup :=
  let t := cacheFin (fun j ↦ cacheOffset fun α ↦ totalCoarseTime B W (j,α))
  let tw := cacheFin (fun j ↦ cacheOffset fun α ↦ coarseTimeWeight (j,α))
  let z := cacheFin (fun k ↦ cacheOffset fun β ↦ totalCoarseObs (k,β))
  { phase := totalCoarsePhase B.neg
    kInput := fun p ↦ t p.1 p.2
    timeWeight := fun p ↦ tw p.1 p.2
    obsWeight := fun q ↦ z q.1 q.2 }

theorem totalCoarseZero_valid {B W : DyadicBox} {b w : ℝ}
    (hb : B.Holds b) (hw : W.Holds w) (hb' : |b| ≤ 9/4) (hW : 0 < W.lo) :
    (totalCoarseZero B W).Valid b w := by
  exact ⟨totalCoarsePhase_valid (holds_neg hb) (by simpa only [abs_neg] using hb'),
    fun p ↦ by simpa [totalCoarseZero] using totalCoarseTime_sound hb hw hb' hW p,
    fun p ↦ by simpa [totalCoarseZero] using coarseTimeWeight_sound p,
    fun q ↦ by simpa [totalCoarseZero] using totalCoarseObs_sound q⟩

#print axioms DyadicBox.holds_expTotal
#print axioms totalCoarsePhase_valid
#print axioms totalCoarseZero_valid
end MathProofs.SequentialRobustLearning
