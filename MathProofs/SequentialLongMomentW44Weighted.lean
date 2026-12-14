import MathProofs.SequentialLongMomentW44Table

namespace MathProofs.SequentialRobustLearning
set_option maxRecDepth 65536
set_option maxHeartbeats 120000000

def weightedMomentW44 (i : ℕ) : ℚ := momentBoundW44 i*(4/5:ℚ)^i

private theorem weighted00 :
    (∑ i ∈ Finset.range 10, weightedMomentW44 i) ≤ (1:ℚ)/10^15 := by
  decide +kernel

private theorem weighted01 :
    (∑ i ∈ Finset.range 10, weightedMomentW44 (10+i)) ≤ (1:ℚ)/10^15 := by
  decide +kernel

private theorem weighted02 :
    (∑ i ∈ Finset.range 10, weightedMomentW44 (20+i)) ≤ (1:ℚ)/10^15 := by
  decide +kernel

private theorem weighted03 :
    (∑ i ∈ Finset.range 10, weightedMomentW44 (30+i)) ≤ (1:ℚ)/10^15 := by
  decide +kernel

private theorem weighted04 :
    (∑ i ∈ Finset.range 10, weightedMomentW44 (40+i)) ≤ (77:ℚ)/10^15 := by
  decide +kernel

private theorem weighted05 :
    (∑ i ∈ Finset.range 10, weightedMomentW44 (50+i)) ≤ (752:ℚ)/10^15 := by
  decide +kernel

private theorem weighted06 :
    (∑ i ∈ Finset.range 10, weightedMomentW44 (60+i)) ≤ (1285:ℚ)/10^15 := by
  decide +kernel

private theorem weighted07 :
    (∑ i ∈ Finset.range 10, weightedMomentW44 (70+i)) ≤ (889:ℚ)/10^15 := by
  decide +kernel

private theorem weighted08 :
    (∑ i ∈ Finset.range 10, weightedMomentW44 (80+i)) ≤ (363:ℚ)/10^15 := by
  decide +kernel

private theorem weighted09 :
    (∑ i ∈ Finset.range 10, weightedMomentW44 (90+i)) ≤ (106:ℚ)/10^15 := by
  decide +kernel

private theorem weighted10 :
    (∑ i ∈ Finset.range 10, weightedMomentW44 (100+i)) ≤ (25:ℚ)/10^15 := by
  decide +kernel

private theorem weighted11 :
    (∑ i ∈ Finset.range 10, weightedMomentW44 (110+i)) ≤ (5:ℚ)/10^15 := by
  decide +kernel

private theorem prefix00 : (∑ i ∈ Finset.range 10, weightedMomentW44 i) ≤ (1:ℚ)/10^15 := by
  exact weighted00

private theorem prefix01 : (∑ i ∈ Finset.range 20, weightedMomentW44 i) ≤ (2:ℚ)/10^15 := by
  rw [show 20 = (10:ℕ)+10 from rfl,Finset.sum_range_add]
  exact (add_le_add prefix00 weighted01).trans (by decide +kernel)

private theorem prefix02 : (∑ i ∈ Finset.range 30, weightedMomentW44 i) ≤ (3:ℚ)/10^15 := by
  rw [show 30 = (20:ℕ)+10 from rfl,Finset.sum_range_add]
  exact (add_le_add prefix01 weighted02).trans (by decide +kernel)

private theorem prefix03 : (∑ i ∈ Finset.range 40, weightedMomentW44 i) ≤ (4:ℚ)/10^15 := by
  rw [show 40 = (30:ℕ)+10 from rfl,Finset.sum_range_add]
  exact (add_le_add prefix02 weighted03).trans (by decide +kernel)

private theorem prefix04 : (∑ i ∈ Finset.range 50, weightedMomentW44 i) ≤ (81:ℚ)/10^15 := by
  rw [show 50 = (40:ℕ)+10 from rfl,Finset.sum_range_add]
  exact (add_le_add prefix03 weighted04).trans (by decide +kernel)

private theorem prefix05 : (∑ i ∈ Finset.range 60, weightedMomentW44 i) ≤ (833:ℚ)/10^15 := by
  rw [show 60 = (50:ℕ)+10 from rfl,Finset.sum_range_add]
  exact (add_le_add prefix04 weighted05).trans (by decide +kernel)

private theorem prefix06 : (∑ i ∈ Finset.range 70, weightedMomentW44 i) ≤ (2118:ℚ)/10^15 := by
  rw [show 70 = (60:ℕ)+10 from rfl,Finset.sum_range_add]
  exact (add_le_add prefix05 weighted06).trans (by decide +kernel)

private theorem prefix07 : (∑ i ∈ Finset.range 80, weightedMomentW44 i) ≤ (3007:ℚ)/10^15 := by
  rw [show 80 = (70:ℕ)+10 from rfl,Finset.sum_range_add]
  exact (add_le_add prefix06 weighted07).trans (by decide +kernel)

private theorem prefix08 : (∑ i ∈ Finset.range 90, weightedMomentW44 i) ≤ (3370:ℚ)/10^15 := by
  rw [show 90 = (80:ℕ)+10 from rfl,Finset.sum_range_add]
  exact (add_le_add prefix07 weighted08).trans (by decide +kernel)

private theorem prefix09 : (∑ i ∈ Finset.range 100, weightedMomentW44 i) ≤ (3476:ℚ)/10^15 := by
  rw [show 100 = (90:ℕ)+10 from rfl,Finset.sum_range_add]
  exact (add_le_add prefix08 weighted09).trans (by decide +kernel)

private theorem prefix10 : (∑ i ∈ Finset.range 110, weightedMomentW44 i) ≤ (3501:ℚ)/10^15 := by
  rw [show 110 = (100:ℕ)+10 from rfl,Finset.sum_range_add]
  exact (add_le_add prefix09 weighted10).trans (by decide +kernel)

private theorem prefix11 : (∑ i ∈ Finset.range 120, weightedMomentW44 i) ≤ (3506:ℚ)/10^15 := by
  rw [show 120 = (110:ℕ)+10 from rfl,Finset.sum_range_add]
  exact (add_le_add prefix10 weighted11).trans (by decide +kernel)

theorem weightedMoment_sum_w44 :
    (∑ i ∈ Finset.range 120, weightedMomentW44 i) ≤ (5:ℚ)/10^12 :=
  prefix11.trans (by decide +kernel)
#print axioms weightedMoment_sum_w44
end MathProofs.SequentialRobustLearning
