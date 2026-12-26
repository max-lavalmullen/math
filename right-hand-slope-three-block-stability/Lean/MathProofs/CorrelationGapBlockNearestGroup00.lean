import MathProofs.CorrelationGapBlockNearestOptimal
import MathProofs.CorrelationGapBlockStabilityFinite002
import MathProofs.CorrelationGapBlockStabilityFinite003
import MathProofs.CorrelationGapBlockStabilityFinite004
import MathProofs.CorrelationGapBlockStabilityFinite005
import MathProofs.CorrelationGapBlockStabilityFinite006
import MathProofs.CorrelationGapBlockStabilityFinite007
import MathProofs.CorrelationGapBlockStabilityFinite008
import MathProofs.CorrelationGapBlockStabilityFinite009
import MathProofs.CorrelationGapBlockStabilityFinite010
import MathProofs.CorrelationGapBlockStabilityFinite011
import MathProofs.CorrelationGapBlockStabilityFinite013
import MathProofs.CorrelationGapBlockStabilityFinite014
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite002
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Finset hiding expect
noncomputable section
theorem nearest : SharpNearest 2 sharpK := by
  apply sharp_nearest_from_fixed sharpK (basisMass c w) sharp_stability
  apply basis_attained_optimal (by decide) coeff epos optimum c w
  · intro i; fin_cases i <;> norm_num [w,weights]
  · rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass
  · exact panelGrid_zero counts mass.count_le zero
#print axioms nearest
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite002
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite003
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Finset hiding expect
noncomputable section
theorem nearest : SharpNearest 3 sharpK := by
  apply sharp_nearest_from_fixed sharpK (basisMass c w) sharp_stability
  apply basis_attained_optimal (by decide) coeff epos optimum c w
  · intro i; fin_cases i <;> norm_num [w,weights]
  · rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass
  · exact panelGrid_zero counts mass.count_le zero
#print axioms nearest
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite003
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite004
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Finset hiding expect
noncomputable section
theorem nearest : SharpNearest 4 sharpK := by
  apply sharp_nearest_from_fixed sharpK (basisMass c w) sharp_stability
  apply basis_attained_optimal (by decide) coeff epos optimum c w
  · intro i; fin_cases i <;> norm_num [w,weights]
  · rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass
  · exact panelGrid_zero counts mass.count_le zero
#print axioms nearest
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite004
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite005
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Finset hiding expect
noncomputable section
theorem nearest : SharpNearest 5 sharpK := by
  apply sharp_nearest_from_fixed sharpK (basisMass c w) sharp_stability
  apply basis_attained_optimal (by decide) coeff epos optimum c w
  · intro i; fin_cases i <;> norm_num [w,weights]
  · rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass
  · exact panelGrid_zero counts mass.count_le zero
#print axioms nearest
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite005
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite006
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Finset hiding expect
noncomputable section
theorem nearest : SharpNearest 6 sharpK := by
  apply sharp_nearest_from_fixed sharpK (basisMass c w) sharp_stability
  apply basis_attained_optimal (by decide) coeff epos optimum c w
  · intro i; fin_cases i <;> norm_num [w,weights]
  · rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass
  · exact panelGrid_zero counts mass.count_le zero
#print axioms nearest
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite006
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite007
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Finset hiding expect
noncomputable section
theorem nearest : SharpNearest 7 sharpK := by
  apply sharp_nearest_from_fixed sharpK (basisMass c w) sharp_stability
  apply basis_attained_optimal (by decide) coeff epos optimum c w
  · intro i; fin_cases i <;> norm_num [w,weights]
  · rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass
  · exact panelGrid_zero counts mass.count_le zero
#print axioms nearest
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite007
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite008
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Finset hiding expect
noncomputable section
theorem nearest : SharpNearest 8 sharpK := by
  apply sharp_nearest_from_fixed sharpK (basisMass c w) sharp_stability
  apply basis_attained_optimal (by decide) coeff epos optimum c w
  · intro i; fin_cases i <;> norm_num [w,weights]
  · rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass
  · exact panelGrid_zero counts mass.count_le zero
#print axioms nearest
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite008
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite009
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Finset hiding expect
noncomputable section
theorem nearest : SharpNearest 9 sharpK := by
  apply sharp_nearest_from_fixed sharpK (basisMass c w) sharp_stability
  apply basis_attained_optimal (by decide) coeff epos optimum c w
  · intro i; fin_cases i <;> norm_num [w,weights]
  · rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass
  · exact panelGrid_zero counts mass.count_le zero
#print axioms nearest
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite009
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite010
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Finset hiding expect
noncomputable section
theorem nearest : SharpNearest 10 sharpK := by
  apply sharp_nearest_from_fixed sharpK (basisMass c w) sharp_stability
  apply basis_attained_optimal (by decide) coeff epos optimum c w
  · intro i; fin_cases i <;> norm_num [w,weights]
  · rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass
  · exact panelGrid_zero counts mass.count_le zero
#print axioms nearest
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite010
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite011
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Finset hiding expect
noncomputable section
theorem nearest : SharpNearest 11 sharpK := by
  apply sharp_nearest_from_fixed sharpK (basisMass c w) sharp_stability
  apply basis_attained_optimal (by decide) coeff epos optimum c w
  · intro i; fin_cases i <;> norm_num [w,weights]
  · rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass
  · exact panelGrid_zero counts mass.count_le zero
#print axioms nearest
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite011
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite013
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Finset hiding expect
noncomputable section
theorem nearest : SharpNearest 13 sharpK := by
  apply sharp_nearest_from_fixed sharpK (basisMass c w) sharp_stability
  apply basis_attained_optimal (by decide) coeff epos optimum c w
  · intro i; fin_cases i <;> norm_num [w,weights]
  · rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass
  · exact panelGrid_zero counts mass.count_le zero
#print axioms nearest
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite013
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite014
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Finset hiding expect
noncomputable section
theorem nearest : SharpNearest 14 sharpK := by
  apply sharp_nearest_from_fixed sharpK (basisMass c w) sharp_stability
  apply basis_attained_optimal (by decide) coeff epos optimum c w
  · intro i; fin_cases i <;> norm_num [w,weights]
  · rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass
  · exact panelGrid_zero counts mass.count_le zero
#print axioms nearest
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite014
