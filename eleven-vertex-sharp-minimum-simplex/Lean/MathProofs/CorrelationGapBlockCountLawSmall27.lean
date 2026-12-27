import MathProofs.CorrelationGapBlockZeroSmall27
import MathProofs.CorrelationGapBlockGridMatrixSmall27
import MathProofs.CorrelationGapBlockCountUniqueness
namespace MathProofs.CorrelationGapBlockGridReduction
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace Small27
theorem root_atoms (x:Triple)(H:x∈roots):∃v,x=sortedAtom counts v:=by
  simp [roots] at H
  rcases H with rfl|rfl|rfl|rfl
  all_goals first | exact ⟨0,by decide⟩ | exact ⟨1,by decide⟩ | exact ⟨2,by decide⟩ | exact ⟨3,by decide⟩
theorem optimal_count_law (q:Law (Ground 3 27))(hq:IsPI q (fun _=>1/3))
    (E:expect q coverage=threeOpt 27):CountLawResult q counts weights 2925:=by
  have he:0<coeff.e:=by norm_num [coeff,integerCoeff]
  have N:GridNonneg 27 coeff.a coeff.b coeff.c coeff.d coeff.e:=finiteCheck_grid 27 (657558:ℤ) (-58797:ℤ) (1314:ℤ) (3488:ℤ) (325:ℤ) (by norm_num) check
  have X:=exact_from_grid_mass he N mass zero
  rw [X] at E
  apply count_law_from_support (by decide) q hq mass matrix_det_small27
  intro S hS
  have Z:=sortedCounts_zero (by decide) coeff q hq he N E S hS
  have B:=sorted_triple (blockCount S 0) (blockCount S 1) (blockCount S 2)
  change (sortedBlockCounts S).1≤(sortedBlockCounts S).2.1 ∧ (sortedBlockCounts S).2.1≤(sortedBlockCounts S).2.2 at B
  have R:=zero_classified _ _ _ B.1 B.2 Z
  exact root_atoms _ R
#print axioms optimal_count_law
end Small27

namespace Small28
theorem root_atoms (x:Triple)(H:x∈roots):∃v,x=sortedAtom counts v:=by
  simp [roots] at H
  rcases H with rfl|rfl|rfl|rfl
  all_goals first | exact ⟨0,by decide⟩ | exact ⟨1,by decide⟩ | exact ⟨2,by decide⟩ | exact ⟨3,by decide⟩
theorem optimal_count_law (q:Law (Ground 3 28))(hq:IsPI q (fun _=>1/3))
    (E:expect q coverage=threeOpt 28):CountLawResult q counts weights 154071:=by
  have he:0<coeff.e:=by norm_num [coeff,integerCoeff]
  have N:GridNonneg 28 coeff.a coeff.b coeff.c coeff.d coeff.e:=finiteCheck_grid 28 (6586272:ℤ) (-549396:ℤ) (11457:ℤ) (30592:ℤ) (2703:ℤ) (by norm_num) check
  have X:=exact_from_grid_mass he N mass zero
  rw [X] at E
  apply count_law_from_support (by decide) q hq mass matrix_det_small28
  intro S hS
  have Z:=sortedCounts_zero (by decide) coeff q hq he N E S hS
  have B:=sorted_triple (blockCount S 0) (blockCount S 1) (blockCount S 2)
  change (sortedBlockCounts S).1≤(sortedBlockCounts S).2.1 ∧ (sortedBlockCounts S).2.1≤(sortedBlockCounts S).2.2 at B
  have R:=zero_classified _ _ _ B.1 B.2 Z
  exact root_atoms _ R
#print axioms optimal_count_law
end Small28

namespace Small29
theorem root_atoms (x:Triple)(H:x∈roots):∃v,x=sortedAtom counts v:=by
  simp [roots] at H
  rcases H with rfl|rfl|rfl|rfl
  all_goals first | exact ⟨0,by decide⟩ | exact ⟨1,by decide⟩ | exact ⟨2,by decide⟩ | exact ⟨3,by decide⟩
theorem optimal_count_law (q:Law (Ground 3 29))(hq:IsPI q (fun _=>1/3))
    (E:expect q coverage=threeOpt 29):CountLawResult q counts weights 533835:=by
  have he:0<coeff.e:=by norm_num [coeff,integerCoeff]
  have N:GridNonneg 29 coeff.a coeff.b coeff.c coeff.d coeff.e:=finiteCheck_grid 29 (155746675:ℤ) (-12710567:ℤ) (259228:ℤ) (690715:ℤ) (59315:ℤ) (by norm_num) check
  have X:=exact_from_grid_mass he N mass zero
  rw [X] at E
  apply count_law_from_support (by decide) q hq mass matrix_det_small29
  intro S hS
  have Z:=sortedCounts_zero (by decide) coeff q hq he N E S hS
  have B:=sorted_triple (blockCount S 0) (blockCount S 1) (blockCount S 2)
  change (sortedBlockCounts S).1≤(sortedBlockCounts S).2.1 ∧ (sortedBlockCounts S).2.1≤(sortedBlockCounts S).2.2 at B
  have R:=zero_classified _ _ _ B.1 B.2 Z
  exact root_atoms _ R
#print axioms optimal_count_law
end Small29

namespace Small30
theorem root_atoms (x:Triple)(H:x∈roots):∃v,x=sortedAtom counts v:=by
  simp [roots] at H
  rcases H with rfl|rfl|rfl|rfl
  all_goals first | exact ⟨0,by decide⟩ | exact ⟨1,by decide⟩ | exact ⟨2,by decide⟩ | exact ⟨3,by decide⟩
theorem optimal_count_law (q:Law (Ground 3 30))(hq:IsPI q (fun _=>1/3))
    (E:expect q coverage=threeOpt 30):CountLawResult q counts weights 189:=by
  have he:0<coeff.e:=by norm_num [coeff,integerCoeff]
  have N:GridNonneg 30 coeff.a coeff.b coeff.c coeff.d coeff.e:=finiteCheck_grid 30 (1057500:ℤ) (-84800:ℤ) (1700:ℤ) (4515:ℤ) (378:ℤ) (by norm_num) check
  have X:=exact_from_grid_mass he N mass zero
  rw [X] at E
  apply count_law_from_support (by decide) q hq mass matrix_det_small30
  intro S hS
  have Z:=sortedCounts_zero (by decide) coeff q hq he N E S hS
  have B:=sorted_triple (blockCount S 0) (blockCount S 1) (blockCount S 2)
  change (sortedBlockCounts S).1≤(sortedBlockCounts S).2.1 ∧ (sortedBlockCounts S).2.1≤(sortedBlockCounts S).2.2 at B
  have R:=zero_classified _ _ _ B.1 B.2 Z
  exact root_atoms _ R
#print axioms optimal_count_law
end Small30

namespace Small31
theorem root_atoms (x:Triple)(H:x∈roots):∃v,x=sortedAtom counts v:=by
  simp [roots] at H
  rcases H with rfl|rfl|rfl|rfl
  all_goals first | exact ⟨0,by decide⟩ | exact ⟨1,by decide⟩ | exact ⟨2,by decide⟩ | exact ⟨3,by decide⟩
theorem optimal_count_law (q:Law (Ground 3 31))(hq:IsPI q (fun _=>1/3))
    (E:expect q coverage=threeOpt 31):CountLawResult q counts weights 238329:=by
  have he:0<coeff.e:=by norm_num [coeff,integerCoeff]
  have N:GridNonneg 31 coeff.a coeff.b coeff.c coeff.d coeff.e:=finiteCheck_grid 31 (962550:ℤ) (-72505:ℤ) (1365:ℤ) (3647:ℤ) (291:ℤ) (by norm_num) check
  have X:=exact_from_grid_mass he N mass zero
  rw [X] at E
  apply count_law_from_support (by decide) q hq mass matrix_det_small31
  intro S hS
  have Z:=sortedCounts_zero (by decide) coeff q hq he N E S hS
  have B:=sorted_triple (blockCount S 0) (blockCount S 1) (blockCount S 2)
  change (sortedBlockCounts S).1≤(sortedBlockCounts S).2.1 ∧ (sortedBlockCounts S).2.1≤(sortedBlockCounts S).2.2 at B
  have R:=zero_classified _ _ _ B.1 B.2 Z
  exact root_atoms _ R
#print axioms optimal_count_law
end Small31
end
end MathProofs.CorrelationGapBlockGridReduction
