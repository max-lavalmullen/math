import MathProofs.SequentialEntropyWeightQuadW34
import MathProofs.SequentialEntropyWeightW34Values

open scoped BigOperators
open Set MeasureTheory
namespace MathProofs.SequentialRobustLearning.EntropyWeightW34
open DyadicBox
noncomputable section
set_option maxHeartbeats 2000000

def liftPrefix (j : Fin 52) : Fin 100 := ⟨j.val, j.isLt.trans (by decide)⟩

private def liftPrefixNode (p : QNode 52) : QNode 100 := (liftPrefix p.1,p.2)

private theorem prefixNode (p : QNode 52) :
    compositeNode 0 (26/5) 52 p = compositeNode 0 10 100 (liftPrefixNode p) := by
  simp [compositeNode, panelCenter, panelPoint, panelStep, liftPrefixNode, liftPrefix]
  ring

private theorem prefixWeight (p : QNode 52) :
    compositeWeight 0 (26/5) 52 p = compositeWeight 0 10 100 (liftPrefixNode p) := by
  norm_num [compositeWeight,panelStep,liftPrefixNode]

private theorem prefixTile (j : Fin 52) :
    (obsTile j).map liftPrefixNode = obsTile (liftPrefix j) := by
  simp only [obsTile,List.map_map,Function.comp_apply,liftPrefixNode]
  rfl

private theorem prefixFlat {A B : Type} (s : List A) (f : A → List B) (g : B → ℝ) :
    ((s.flatMap f).map g).sum = (s.map (fun a ↦ ((f a).map g).sum)).sum := by
  induction s with
  | nil => rfl
  | cons a s ih => simp [List.flatMap_cons,List.sum_append,ih]

theorem weightPrefix_sound {b w : ℝ} (hB : B.Holds b) (hW : W.Holds w)
    (hRows : ∀ j : Fin 52, weightSumBoxes B W (obsTile (liftPrefix j)) = some (rows (liftPrefix j))) :
    (addBoxes (fun j ↦ rows (liftPrefix j)) (List.finRange 52)).Holds
      (compositePanelRule 0 (26/5) 52 (entropyWeightDensity b w)) := by
  rw [compositePanelRule_eq_sum,←quadNodes_sum,quadNodes_partition,prefixFlat]
  apply addBoxes_sound
  intro j _
  have H := weightSumBoxes_sound hB hW (hRows j)
  simp_rw [prefixWeight,prefixNode]
  rw [← prefixTile j,List.map_map] at H
  exact H

private theorem entropyWeight_nonneg {b w z : ℝ} (hw : w ∈ Ioo 0 1) :
    0 ≤ entropyWeightDensity b w z := by
  have hM := (gapMix_pos hw (gapLikelihood_pos b 1 z)).le
  have hp := (phi_pos z).le
  unfold entropyWeightDensity
  positivity

private theorem prefix_mono {f : ℝ → ℝ} (hc : Continuous f) (hp : ∀ x, 0 ≤ f x) :
    (∫ z in (0:ℝ)..(26/5), f z) ≤ ∫ z in (0:ℝ)..10, f z := by
  have h := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ:=volume) 0 (26/5)) (hc.intervalIntegrable (26/5) 10)
  have hnon : 0 ≤ ∫ z in (26/5:ℝ)..10, f z :=
    intervalIntegral.integral_nonneg (by norm_num) (fun z _ ↦ hp z)
  rw [←h]
  exact le_add_of_nonneg_right hnon

theorem prefix_le_full {b w : ℝ} (hw : w ∈ Ioo 0 1) :
    (∫ z in (0:ℝ)..(26/5), entropyWeightDensity b w z) ≤
      ∫ z in (0:ℝ)..10, entropyWeightDensity b w z := by
  let L := gapLikelihood b 1
  have hL : Continuous L := by unfold L gapLikelihood; fun_prop
  have hp : Continuous phi := continuous_iff_continuousAt.mpr fun z ↦ (hasDerivAt_phi z).continuousAt
  have hM : Continuous (fun z ↦ gapMix w (L z)) := by unfold gapMix; fun_prop
  have hCont : Continuous (entropyWeightDensity b w) :=
    (hp.mul ((hL.sub continuous_const).pow 2)).div hM (fun z ↦
      (gapMix_pos hw (gapLikelihood_pos b 1 z)).ne')
  exact prefix_mono hCont (fun z ↦ entropyWeight_nonneg (b:=b) (z:=z) hw)

#print axioms weightPrefix_sound
#print axioms prefix_le_full
end
end MathProofs.SequentialRobustLearning.EntropyWeightW34
