import MathProofs.CorrelationGapBlockZeroSmall57
import MathProofs.CorrelationGapBlockGridMatrixSmall57
import MathProofs.CorrelationGapBlockCountUniqueness
namespace MathProofs.CorrelationGapBlockGridReduction
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace Small57
theorem root_atoms (x:Triple)(H:x∈roots):∃v,x=sortedAtom counts v:=by
  simp [roots] at H
  rcases H with rfl|rfl|rfl|rfl
  all_goals first | exact ⟨0,by decide⟩ | exact ⟨1,by decide⟩ | exact ⟨2,by decide⟩ | exact ⟨3,by decide⟩
theorem optimal_count_law (q:Law (Ground 3 57))(hq:IsPI q (fun _=>1/3))
    (E:expect q coverage=threeOpt 57):CountLawResult q counts weights 4629:=by
  have he:0<coeff.e:=by norm_num [coeff,integerCoeff]
  have N:GridNonneg 57 coeff.a coeff.b coeff.c coeff.d coeff.e:=finiteCheck_grid 57 (91855728:ℤ) (-3819741:ℤ) (39710:ℤ) (105830:ℤ) (4629:ℤ) (by norm_num) check
  have X:=exact_from_grid_mass he N mass zero
  rw [X] at E
  apply count_law_from_support (by decide) q hq mass matrix_det_small57
  intro S hS
  have Z:=sortedCounts_zero (by decide) coeff q hq he N E S hS
  have B:=sorted_triple (blockCount S 0) (blockCount S 1) (blockCount S 2)
  change (sortedBlockCounts S).1≤(sortedBlockCounts S).2.1 ∧ (sortedBlockCounts S).2.1≤(sortedBlockCounts S).2.2 at B
  have R:=zero_classified _ _ _ B.1 B.2 Z
  exact root_atoms _ R
#print axioms optimal_count_law
end Small57

namespace Small58
theorem root_atoms (x:Triple)(H:x∈roots):∃v,x=sortedAtom counts v:=by
  simp [roots] at H
  rcases H with rfl|rfl|rfl|rfl
  all_goals first | exact ⟨0,by decide⟩ | exact ⟨1,by decide⟩ | exact ⟨2,by decide⟩ | exact ⟨3,by decide⟩
theorem optimal_count_law (q:Law (Ground 3 58))(hq:IsPI q (fun _=>1/3))
    (E:expect q coverage=threeOpt 58):CountLawResult q counts weights 8507889:=by
  have he:0<coeff.e:=by norm_num [coeff,integerCoeff]
  have N:GridNonneg 58 coeff.a coeff.b coeff.c coeff.d coeff.e:=finiteCheck_grid 58 (525543800:ℤ) (-21144226:ℤ) (212667:ℤ) (568434:ℤ) (24239:ℤ) (by norm_num) check
  have X:=exact_from_grid_mass he N mass zero
  rw [X] at E
  apply count_law_from_support (by decide) q hq mass matrix_det_small58
  intro S hS
  have Z:=sortedCounts_zero (by decide) coeff q hq he N E S hS
  have B:=sorted_triple (blockCount S 0) (blockCount S 1) (blockCount S 2)
  change (sortedBlockCounts S).1≤(sortedBlockCounts S).2.1 ∧ (sortedBlockCounts S).2.1≤(sortedBlockCounts S).2.2 at B
  have R:=zero_classified _ _ _ B.1 B.2 Z
  exact root_atoms _ R
#print axioms optimal_count_law
end Small58

namespace Small59
theorem root_atoms (x:Triple)(H:x∈roots):∃v,x=sortedAtom counts v:=by
  simp [roots] at H
  rcases H with rfl|rfl|rfl|rfl
  all_goals first | exact ⟨0,by decide⟩ | exact ⟨1,by decide⟩ | exact ⟨2,by decide⟩ | exact ⟨3,by decide⟩
theorem optimal_count_law (q:Law (Ground 3 59))(hq:IsPI q (fun _=>1/3))
    (E:expect q coverage=threeOpt 59):CountLawResult q counts weights 17545515:=by
  have he:0<coeff.e:=by norm_num [coeff,integerCoeff]
  have N:GridNonneg 59 coeff.a coeff.b coeff.c coeff.d coeff.e:=finiteCheck_grid 59 (262625375450:ℤ) (-10460561059:ℤ) (104161071:ℤ) (278029310:ℤ) (11697010:ℤ) (by norm_num) check
  have X:=exact_from_grid_mass he N mass zero
  rw [X] at E
  apply count_law_from_support (by decide) q hq mass matrix_det_small59
  intro S hS
  have Z:=sortedCounts_zero (by decide) coeff q hq he N E S hS
  have B:=sorted_triple (blockCount S 0) (blockCount S 1) (blockCount S 2)
  change (sortedBlockCounts S).1≤(sortedBlockCounts S).2.1 ∧ (sortedBlockCounts S).2.1≤(sortedBlockCounts S).2.2 at B
  have R:=zero_classified _ _ _ B.1 B.2 Z
  exact root_atoms _ R
#print axioms optimal_count_law
end Small59

namespace Small60
theorem root_atoms (x:Triple)(H:x∈roots):∃v,x=sortedAtom counts v:=by
  simp [roots] at H
  rcases H with rfl|rfl|rfl|rfl
  all_goals first | exact ⟨0,by decide⟩ | exact ⟨1,by decide⟩ | exact ⟨2,by decide⟩ | exact ⟨3,by decide⟩
theorem optimal_count_law (q:Law (Ground 3 60))(hq:IsPI q (fun _=>1/3))
    (E:expect q coverage=threeOpt 60):CountLawResult q counts weights 2613:=by
  have he:0<coeff.e:=by norm_num [coeff,integerCoeff]
  have N:GridNonneg 60 coeff.a coeff.b coeff.c coeff.d coeff.e:=finiteCheck_grid 60 (60588000:ℤ) (-2391600:ℤ) (23600:ℤ) (62910:ℤ) (2613:ℤ) (by norm_num) check
  have X:=exact_from_grid_mass he N mass zero
  rw [X] at E
  apply count_law_from_support (by decide) q hq mass matrix_det_small60
  intro S hS
  have Z:=sortedCounts_zero (by decide) coeff q hq he N E S hS
  have B:=sorted_triple (blockCount S 0) (blockCount S 1) (blockCount S 2)
  change (sortedBlockCounts S).1≤(sortedBlockCounts S).2.1 ∧ (sortedBlockCounts S).2.1≤(sortedBlockCounts S).2.2 at B
  have R:=zero_classified _ _ _ B.1 B.2 Z
  exact root_atoms _ R
#print axioms optimal_count_law
end Small60

namespace Small61
theorem root_atoms (x:Triple)(H:x∈roots):∃v,x=sortedAtom counts v:=by
  simp [roots] at H
  rcases H with rfl|rfl|rfl|rfl
  all_goals first | exact ⟨0,by decide⟩ | exact ⟨1,by decide⟩ | exact ⟨2,by decide⟩ | exact ⟨3,by decide⟩
theorem optimal_count_law (q:Law (Ground 3 61))(hq:IsPI q (fun _=>1/3))
    (E:expect q coverage=threeOpt 61):CountLawResult q counts weights 5088141:=by
  have he:0<coeff.e:=by norm_num [coeff,integerCoeff]
  have N:GridNonneg 61 coeff.a coeff.b coeff.c coeff.d coeff.e:=finiteCheck_grid 61 (1043429400:ℤ) (-39914870:ℤ) (381710:ℤ) (1020289:ℤ) (41367:ℤ) (by norm_num) check
  have X:=exact_from_grid_mass he N mass zero
  rw [X] at E
  apply count_law_from_support (by decide) q hq mass matrix_det_small61
  intro S hS
  have Z:=sortedCounts_zero (by decide) coeff q hq he N E S hS
  have B:=sorted_triple (blockCount S 0) (blockCount S 1) (blockCount S 2)
  change (sortedBlockCounts S).1≤(sortedBlockCounts S).2.1 ∧ (sortedBlockCounts S).2.1≤(sortedBlockCounts S).2.2 at B
  have R:=zero_classified _ _ _ B.1 B.2 Z
  exact root_atoms _ R
#print axioms optimal_count_law
end Small61
end
end MathProofs.CorrelationGapBlockGridReduction
