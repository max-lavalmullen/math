import MathProofs.CorrelationGapBlockZeroSmall07
import MathProofs.CorrelationGapBlockGridMatrixSmall07
import MathProofs.CorrelationGapBlockCountUniqueness
namespace MathProofs.CorrelationGapBlockGridReduction
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace Small7
theorem root_atoms (x:Triple)(H:x∈roots):∃v,x=sortedAtom counts v:=by
  simp [roots] at H
  rcases H with rfl|rfl|rfl|rfl
  all_goals first | exact ⟨0,by decide⟩ | exact ⟨1,by decide⟩ | exact ⟨2,by decide⟩ | exact ⟨3,by decide⟩
theorem optimal_count_law (q:Law (Ground 3 7))(hq:IsPI q (fun _=>1/3))
    (E:expect q coverage=threeOpt 7):CountLawResult q counts weights 45:=by
  have he:0<coeff.e:=by norm_num [coeff,integerCoeff]
  have N:GridNonneg 7 coeff.a coeff.b coeff.c coeff.d coeff.e:=finiteCheck_grid 7 (1554:ℤ) (-529:ℤ) (45:ℤ) (118:ℤ) (42:ℤ) (by norm_num) check
  have X:=exact_from_grid_mass he N mass zero
  rw [X] at E
  apply count_law_from_support (by decide) q hq mass matrix_det_small7
  intro S hS
  have Z:=sortedCounts_zero (by decide) coeff q hq he N E S hS
  have B:=sorted_triple (blockCount S 0) (blockCount S 1) (blockCount S 2)
  change (sortedBlockCounts S).1≤(sortedBlockCounts S).2.1 ∧ (sortedBlockCounts S).2.1≤(sortedBlockCounts S).2.2 at B
  have R:=zero_classified _ _ _ B.1 B.2 Z
  exact root_atoms _ R
#print axioms optimal_count_law
end Small7

namespace Small8
theorem root_atoms (x:Triple)(H:x∈roots):∃v,x=sortedAtom counts v:=by
  simp [roots] at H
  rcases H with rfl|rfl|rfl|rfl
  all_goals first | exact ⟨0,by decide⟩ | exact ⟨1,by decide⟩ | exact ⟨2,by decide⟩ | exact ⟨3,by decide⟩
theorem optimal_count_law (q:Law (Ground 3 8))(hq:IsPI q (fun _=>1/3))
    (E:expect q coverage=threeOpt 8):CountLawResult q counts weights 408:=by
  have he:0<coeff.e:=by norm_num [coeff,integerCoeff]
  have N:GridNonneg 8 coeff.a coeff.b coeff.c coeff.d coeff.e:=finiteCheck_grid 8 (56728:ℤ) (-17337:ℤ) (1319:ℤ) (3454:ℤ) (1088:ℤ) (by norm_num) check
  have X:=exact_from_grid_mass he N mass zero
  rw [X] at E
  apply count_law_from_support (by decide) q hq mass matrix_det_small8
  intro S hS
  have Z:=sortedCounts_zero (by decide) coeff q hq he N E S hS
  have B:=sorted_triple (blockCount S 0) (blockCount S 1) (blockCount S 2)
  change (sortedBlockCounts S).1≤(sortedBlockCounts S).2.1 ∧ (sortedBlockCounts S).2.1≤(sortedBlockCounts S).2.2 at B
  have R:=zero_classified _ _ _ B.1 B.2 Z
  exact root_atoms _ R
#print axioms optimal_count_law
end Small8

namespace Small9
theorem root_atoms (x:Triple)(H:x∈roots):∃v,x=sortedAtom counts v:=by
  simp [roots] at H
  rcases H with rfl|rfl|rfl|rfl
  all_goals first | exact ⟨0,by decide⟩ | exact ⟨1,by decide⟩ | exact ⟨2,by decide⟩ | exact ⟨3,by decide⟩
theorem optimal_count_law (q:Law (Ground 3 9))(hq:IsPI q (fun _=>1/3))
    (E:expect q coverage=threeOpt 9):CountLawResult q counts weights 297:=by
  have he:0<coeff.e:=by norm_num [coeff,integerCoeff]
  have N:GridNonneg 9 coeff.a coeff.b coeff.c coeff.d coeff.e:=finiteCheck_grid 9 (567:ℤ) (-165:ℤ) (12:ℤ) (31:ℤ) (9:ℤ) (by norm_num) check
  have X:=exact_from_grid_mass he N mass zero
  rw [X] at E
  apply count_law_from_support (by decide) q hq mass matrix_det_small9
  intro S hS
  have Z:=sortedCounts_zero (by decide) coeff q hq he N E S hS
  have B:=sorted_triple (blockCount S 0) (blockCount S 1) (blockCount S 2)
  change (sortedBlockCounts S).1≤(sortedBlockCounts S).2.1 ∧ (sortedBlockCounts S).2.1≤(sortedBlockCounts S).2.2 at B
  have R:=zero_classified _ _ _ B.1 B.2 Z
  exact root_atoms _ R
#print axioms optimal_count_law
end Small9

namespace Small10
theorem root_atoms (x:Triple)(H:x∈roots):∃v,x=sortedAtom counts v:=by
  simp [roots] at H
  rcases H with rfl|rfl|rfl|rfl
  all_goals first | exact ⟨0,by decide⟩ | exact ⟨1,by decide⟩ | exact ⟨2,by decide⟩ | exact ⟨3,by decide⟩
theorem optimal_count_law (q:Law (Ground 3 10))(hq:IsPI q (fun _=>1/3))
    (E:expect q coverage=threeOpt 10):CountLawResult q counts weights 189:=by
  have he:0<coeff.e:=by norm_num [coeff,integerCoeff]
  have N:GridNonneg 10 coeff.a coeff.b coeff.c coeff.d coeff.e:=finiteCheck_grid 10 (6570:ℤ) (-1549:ℤ) (91:ℤ) (242:ℤ) (60:ℤ) (by norm_num) check
  have X:=exact_from_grid_mass he N mass zero
  rw [X] at E
  apply count_law_from_support (by decide) q hq mass matrix_det_small10
  intro S hS
  have Z:=sortedCounts_zero (by decide) coeff q hq he N E S hS
  have B:=sorted_triple (blockCount S 0) (blockCount S 1) (blockCount S 2)
  change (sortedBlockCounts S).1≤(sortedBlockCounts S).2.1 ∧ (sortedBlockCounts S).2.1≤(sortedBlockCounts S).2.2 at B
  have R:=zero_classified _ _ _ B.1 B.2 Z
  exact root_atoms _ R
#print axioms optimal_count_law
end Small10

namespace Small11
theorem root_atoms (x:Triple)(H:x∈roots):∃v,x=sortedAtom counts v:=by
  simp [roots] at H
  rcases H with rfl|rfl|rfl|rfl
  all_goals first | exact ⟨0,by decide⟩ | exact ⟨1,by decide⟩ | exact ⟨2,by decide⟩ | exact ⟨3,by decide⟩
theorem optimal_count_law (q:Law (Ground 3 11))(hq:IsPI q (fun _=>1/3))
    (E:expect q coverage=threeOpt 11):CountLawResult q counts weights 20241:=by
  have he:0<coeff.e:=by norm_num [coeff,integerCoeff]
  have N:GridNonneg 11 coeff.a coeff.b coeff.c coeff.d coeff.e:=finiteCheck_grid 11 (929709:ℤ) (-204272:ℤ) (11219:ℤ) (29529:ℤ) (6747:ℤ) (by norm_num) check
  have X:=exact_from_grid_mass he N mass zero
  rw [X] at E
  apply count_law_from_support (by decide) q hq mass matrix_det_small11
  intro S hS
  have Z:=sortedCounts_zero (by decide) coeff q hq he N E S hS
  have B:=sorted_triple (blockCount S 0) (blockCount S 1) (blockCount S 2)
  change (sortedBlockCounts S).1≤(sortedBlockCounts S).2.1 ∧ (sortedBlockCounts S).2.1≤(sortedBlockCounts S).2.2 at B
  have R:=zero_classified _ _ _ B.1 B.2 Z
  exact root_atoms _ R
#print axioms optimal_count_law
end Small11
end
end MathProofs.CorrelationGapBlockGridReduction
