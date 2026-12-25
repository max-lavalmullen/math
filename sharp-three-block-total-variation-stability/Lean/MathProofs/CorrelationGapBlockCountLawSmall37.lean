import MathProofs.CorrelationGapBlockZeroSmall37
import MathProofs.CorrelationGapBlockGridMatrixSmall37
import MathProofs.CorrelationGapBlockCountUniqueness
namespace MathProofs.CorrelationGapBlockGridReduction
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace Small37
theorem root_atoms (x:Triple)(H:x∈roots):∃v,x=sortedAtom counts v:=by
  simp [roots] at H
  rcases H with rfl|rfl|rfl|rfl
  all_goals first | exact ⟨0,by decide⟩ | exact ⟨1,by decide⟩ | exact ⟨2,by decide⟩ | exact ⟨3,by decide⟩
theorem optimal_count_law (q:Law (Ground 3 37))(hq:IsPI q (fun _=>1/3))
    (E:expect q coverage=threeOpt 37):CountLawResult q counts weights 1426725:=by
  have he:0<coeff.e:=by norm_num [coeff,integerCoeff]
  have N:GridNonneg 37 coeff.a coeff.b coeff.c coeff.d coeff.e:=finiteCheck_grid 37 (107028864:ℤ) (-6752652:ℤ) (106500:ℤ) (284561:ℤ) (19023:ℤ) (by norm_num) check
  have X:=exact_from_grid_mass he N mass zero
  rw [X] at E
  apply count_law_from_support (by decide) q hq mass matrix_det_small37
  intro S hS
  have Z:=sortedCounts_zero (by decide) coeff q hq he N E S hS
  have B:=sorted_triple (blockCount S 0) (blockCount S 1) (blockCount S 2)
  change (sortedBlockCounts S).1≤(sortedBlockCounts S).2.1 ∧ (sortedBlockCounts S).2.1≤(sortedBlockCounts S).2.2 at B
  have R:=zero_classified _ _ _ B.1 B.2 Z
  exact root_atoms _ R
#print axioms optimal_count_law
end Small37

namespace Small38
theorem root_atoms (x:Triple)(H:x∈roots):∃v,x=sortedAtom counts v:=by
  simp [roots] at H
  rcases H with rfl|rfl|rfl|rfl
  all_goals first | exact ⟨0,by decide⟩ | exact ⟨1,by decide⟩ | exact ⟨2,by decide⟩ | exact ⟨3,by decide⟩
theorem optimal_count_law (q:Law (Ground 3 38))(hq:IsPI q (fun _=>1/3))
    (E:expect q coverage=threeOpt 38):CountLawResult q counts weights 2993313:=by
  have he:0<coeff.e:=by norm_num [coeff,integerCoeff]
  have N:GridNonneg 38 coeff.a coeff.b coeff.c coeff.d coeff.e:=finiteCheck_grid 38 (5935473536:ℤ) (-368468124:ℤ) (5718268:ℤ) (15246548:ℤ) (997771:ℤ) (by norm_num) check
  have X:=exact_from_grid_mass he N mass zero
  rw [X] at E
  apply count_law_from_support (by decide) q hq mass matrix_det_small38
  intro S hS
  have Z:=sortedCounts_zero (by decide) coeff q hq he N E S hS
  have B:=sorted_triple (blockCount S 0) (blockCount S 1) (blockCount S 2)
  change (sortedBlockCounts S).1≤(sortedBlockCounts S).2.1 ∧ (sortedBlockCounts S).2.1≤(sortedBlockCounts S).2.2 at B
  have R:=zero_classified _ _ _ B.1 B.2 Z
  exact root_atoms _ R
#print axioms optimal_count_law
end Small38

namespace Small39
theorem root_atoms (x:Triple)(H:x∈roots):∃v,x=sortedAtom counts v:=by
  simp [roots] at H
  rcases H with rfl|rfl|rfl|rfl
  all_goals first | exact ⟨0,by decide⟩ | exact ⟨1,by decide⟩ | exact ⟨2,by decide⟩ | exact ⟨3,by decide⟩
theorem optimal_count_law (q:Law (Ground 3 39))(hq:IsPI q (fun _=>1/3))
    (E:expect q coverage=threeOpt 39):CountLawResult q counts weights 2193:=by
  have he:0<coeff.e:=by norm_num [coeff,integerCoeff]
  have N:GridNonneg 39 coeff.a coeff.b coeff.c coeff.d coeff.e:=finiteCheck_grid 39 (13702689:ℤ) (-839085:ℤ) (12844:ℤ) (34177:ℤ) (2193:ℤ) (by norm_num) check
  have X:=exact_from_grid_mass he N mass zero
  rw [X] at E
  apply count_law_from_support (by decide) q hq mass matrix_det_small39
  intro S hS
  have Z:=sortedCounts_zero (by decide) coeff q hq he N E S hS
  have B:=sorted_triple (blockCount S 0) (blockCount S 1) (blockCount S 2)
  change (sortedBlockCounts S).1≤(sortedBlockCounts S).2.1 ∧ (sortedBlockCounts S).2.1≤(sortedBlockCounts S).2.2 at B
  have R:=zero_classified _ _ _ B.1 B.2 Z
  exact root_atoms _ R
#print axioms optimal_count_law
end Small39

namespace Small40
theorem root_atoms (x:Triple)(H:x∈roots):∃v,x=sortedAtom counts v:=by
  simp [roots] at H
  rcases H with rfl|rfl|rfl|rfl
  all_goals first | exact ⟨0,by decide⟩ | exact ⟨1,by decide⟩ | exact ⟨2,by decide⟩ | exact ⟨3,by decide⟩
theorem optimal_count_law (q:Law (Ground 3 40))(hq:IsPI q (fun _=>1/3))
    (E:expect q coverage=threeOpt 40):CountLawResult q counts weights 752571:=by
  have he:0<coeff.e:=by norm_num [coeff,integerCoeff]
  have N:GridNonneg 40 coeff.a coeff.b coeff.c coeff.d coeff.e:=finiteCheck_grid 40 (110093360:ℤ) (-6424418:ℤ) (93717:ℤ) (250424:ℤ) (15485:ℤ) (by norm_num) check
  have X:=exact_from_grid_mass he N mass zero
  rw [X] at E
  apply count_law_from_support (by decide) q hq mass matrix_det_small40
  intro S hS
  have Z:=sortedCounts_zero (by decide) coeff q hq he N E S hS
  have B:=sorted_triple (blockCount S 0) (blockCount S 1) (blockCount S 2)
  change (sortedBlockCounts S).1≤(sortedBlockCounts S).2.1 ∧ (sortedBlockCounts S).2.1≤(sortedBlockCounts S).2.2 at B
  have R:=zero_classified _ _ _ B.1 B.2 Z
  exact root_atoms _ R
#print axioms optimal_count_law
end Small40

namespace Small41
theorem root_atoms (x:Triple)(H:x∈roots):∃v,x=sortedAtom counts v:=by
  simp [roots] at H
  rcases H with rfl|rfl|rfl|rfl
  all_goals first | exact ⟨0,by decide⟩ | exact ⟨1,by decide⟩ | exact ⟨2,by decide⟩ | exact ⟨3,by decide⟩
theorem optimal_count_law (q:Law (Ground 3 41))(hq:IsPI q (fun _=>1/3))
    (E:expect q coverage=threeOpt 41):CountLawResult q counts weights 4165287:=by
  have he:0<coeff.e:=by norm_num [coeff,integerCoeff]
  have N:GridNonneg 41 coeff.a coeff.b coeff.c coeff.d coeff.e:=finiteCheck_grid 41 (10391548195:ℤ) (-597429542:ℤ) (8586519:ℤ) (22899541:ℤ) (1388429:ℤ) (by norm_num) check
  have X:=exact_from_grid_mass he N mass zero
  rw [X] at E
  apply count_law_from_support (by decide) q hq mass matrix_det_small41
  intro S hS
  have Z:=sortedCounts_zero (by decide) coeff q hq he N E S hS
  have B:=sorted_triple (blockCount S 0) (blockCount S 1) (blockCount S 2)
  change (sortedBlockCounts S).1≤(sortedBlockCounts S).2.1 ∧ (sortedBlockCounts S).2.1≤(sortedBlockCounts S).2.2 at B
  have R:=zero_classified _ _ _ B.1 B.2 Z
  exact root_atoms _ R
#print axioms optimal_count_law
end Small41
end
end MathProofs.CorrelationGapBlockGridReduction
