import MathProofs.CorrelationGapBlockZeroSmall42
import MathProofs.CorrelationGapBlockGridMatrixSmall42
import MathProofs.CorrelationGapBlockCountUniqueness
namespace MathProofs.CorrelationGapBlockGridReduction
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace Small42
theorem root_atoms (x:Triple)(H:x∈roots):∃v,x=sortedAtom counts v:=by
  simp [roots] at H
  rcases H with rfl|rfl|rfl|rfl
  all_goals first | exact ⟨0,by decide⟩ | exact ⟨1,by decide⟩ | exact ⟨2,by decide⟩ | exact ⟨3,by decide⟩
theorem optimal_count_law (q:Law (Ground 3 42))(hq:IsPI q (fun _=>1/3))
    (E:expect q coverage=threeOpt 42):CountLawResult q counts weights 264:=by
  have he:0<coeff.e:=by norm_num [coeff,integerCoeff]
  have N:GridNonneg 42 coeff.a coeff.b coeff.c coeff.d coeff.e:=finiteCheck_grid 42 (4136580:ℤ) (-234808:ℤ) (3332:ℤ) (8869:ℤ) (528:ℤ) (by norm_num) check
  have X:=exact_from_grid_mass he N mass zero
  rw [X] at E
  apply count_law_from_support (by decide) q hq mass matrix_det_small42
  intro S hS
  have Z:=sortedCounts_zero (by decide) coeff q hq he N E S hS
  have B:=sorted_triple (blockCount S 0) (blockCount S 1) (blockCount S 2)
  change (sortedBlockCounts S).1≤(sortedBlockCounts S).2.1 ∧ (sortedBlockCounts S).2.1≤(sortedBlockCounts S).2.2 at B
  have R:=zero_classified _ _ _ B.1 B.2 Z
  exact root_atoms _ R
#print axioms optimal_count_law
end Small42

namespace Small43
theorem root_atoms (x:Triple)(H:x∈roots):∃v,x=sortedAtom counts v:=by
  simp [roots] at H
  rcases H with rfl|rfl|rfl|rfl
  all_goals first | exact ⟨0,by decide⟩ | exact ⟨1,by decide⟩ | exact ⟨2,by decide⟩ | exact ⟨3,by decide⟩
theorem optimal_count_law (q:Law (Ground 3 43))(hq:IsPI q (fun _=>1/3))
    (E:expect q coverage=threeOpt 43):CountLawResult q counts weights 5141439:=by
  have he:0<coeff.e:=by norm_num [coeff,integerCoeff]
  have N:GridNonneg 43 coeff.a coeff.b coeff.c coeff.d coeff.e:=finiteCheck_grid 43 (522013464:ℤ) (-28334306:ℤ) (384482:ℤ) (1027405:ℤ) (59097:ℤ) (by norm_num) check
  have X:=exact_from_grid_mass he N mass zero
  rw [X] at E
  apply count_law_from_support (by decide) q hq mass matrix_det_small43
  intro S hS
  have Z:=sortedCounts_zero (by decide) coeff q hq he N E S hS
  have B:=sorted_triple (blockCount S 0) (blockCount S 1) (blockCount S 2)
  change (sortedBlockCounts S).1≤(sortedBlockCounts S).2.1 ∧ (sortedBlockCounts S).2.1≤(sortedBlockCounts S).2.2 at B
  have R:=zero_classified _ _ _ B.1 B.2 Z
  exact root_atoms _ R
#print axioms optimal_count_law
end Small43

namespace Small44
theorem root_atoms (x:Triple)(H:x∈roots):∃v,x=sortedAtom counts v:=by
  simp [roots] at H
  rcases H with rfl|rfl|rfl|rfl
  all_goals first | exact ⟨0,by decide⟩ | exact ⟨1,by decide⟩ | exact ⟨2,by decide⟩ | exact ⟨3,by decide⟩
theorem optimal_count_law (q:Law (Ground 3 44))(hq:IsPI q (fun _=>1/3))
    (E:expect q coverage=threeOpt 44):CountLawResult q counts weights 5357109:=by
  have he:0<coeff.e:=by norm_num [coeff,integerCoeff]
  have N:GridNonneg 44 coeff.a coeff.b coeff.c coeff.d coeff.e:=finiteCheck_grid 44 (16542847112:ℤ) (-885635154:ℤ) (11852194:ℤ) (31617902:ℤ) (1785703:ℤ) (by norm_num) check
  have X:=exact_from_grid_mass he N mass zero
  rw [X] at E
  apply count_law_from_support (by decide) q hq mass matrix_det_small44
  intro S hS
  have Z:=sortedCounts_zero (by decide) coeff q hq he N E S hS
  have B:=sorted_triple (blockCount S 0) (blockCount S 1) (blockCount S 2)
  change (sortedBlockCounts S).1≤(sortedBlockCounts S).2.1 ∧ (sortedBlockCounts S).2.1≤(sortedBlockCounts S).2.2 at B
  have R:=zero_classified _ _ _ B.1 B.2 Z
  exact root_atoms _ R
#print axioms optimal_count_law
end Small44

namespace Small45
theorem root_atoms (x:Triple)(H:x∈roots):∃v,x=sortedAtom counts v:=by
  simp [roots] at H
  rcases H with rfl|rfl|rfl|rfl
  all_goals first | exact ⟨0,by decide⟩ | exact ⟨1,by decide⟩ | exact ⟨2,by decide⟩ | exact ⟨3,by decide⟩
theorem optimal_count_law (q:Law (Ground 3 45))(hq:IsPI q (fun _=>1/3))
    (E:expect q coverage=threeOpt 45):CountLawResult q counts weights 8715:=by
  have he:0<coeff.e:=by norm_num [coeff,integerCoeff]
  have N:GridNonneg 45 coeff.a coeff.b coeff.c coeff.d coeff.e:=finiteCheck_grid 45 (5617350:ℤ) (-297165:ℤ) (3930:ℤ) (10464:ℤ) (581:ℤ) (by norm_num) check
  have X:=exact_from_grid_mass he N mass zero
  rw [X] at E
  apply count_law_from_support (by decide) q hq mass matrix_det_small45
  intro S hS
  have Z:=sortedCounts_zero (by decide) coeff q hq he N E S hS
  have B:=sorted_triple (blockCount S 0) (blockCount S 1) (blockCount S 2)
  change (sortedBlockCounts S).1≤(sortedBlockCounts S).2.1 ∧ (sortedBlockCounts S).2.1≤(sortedBlockCounts S).2.2 at B
  have R:=zero_classified _ _ _ B.1 B.2 Z
  exact root_atoms _ R
#print axioms optimal_count_law
end Small45

namespace Small46
theorem root_atoms (x:Triple)(H:x∈roots):∃v,x=sortedAtom counts v:=by
  simp [roots] at H
  rcases H with rfl|rfl|rfl|rfl
  all_goals first | exact ⟨0,by decide⟩ | exact ⟨1,by decide⟩ | exact ⟨2,by decide⟩ | exact ⟨3,by decide⟩
theorem optimal_count_law (q:Law (Ground 3 46))(hq:IsPI q (fun _=>1/3))
    (E:expect q coverage=threeOpt 46):CountLawResult q counts weights 2178153:=by
  have he:0<coeff.e:=by norm_num [coeff,integerCoeff]
  have N:GridNonneg 46 coeff.a coeff.b coeff.c coeff.d coeff.e:=finiteCheck_grid 46 (506580750:ℤ) (-25701885:ℤ) (325965:ℤ) (871214:ℤ) (46842:ℤ) (by norm_num) check
  have X:=exact_from_grid_mass he N mass zero
  rw [X] at E
  apply count_law_from_support (by decide) q hq mass matrix_det_small46
  intro S hS
  have Z:=sortedCounts_zero (by decide) coeff q hq he N E S hS
  have B:=sorted_triple (blockCount S 0) (blockCount S 1) (blockCount S 2)
  change (sortedBlockCounts S).1≤(sortedBlockCounts S).2.1 ∧ (sortedBlockCounts S).2.1≤(sortedBlockCounts S).2.2 at B
  have R:=zero_classified _ _ _ B.1 B.2 Z
  exact root_atoms _ R
#print axioms optimal_count_law
end Small46
end
end MathProofs.CorrelationGapBlockGridReduction
