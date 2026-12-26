import MathProofs.CorrelationGapBlockNearestOptimal
import MathProofs.CorrelationGapBlockStabilityFinite015
import MathProofs.CorrelationGapBlockStabilityFinite016
import MathProofs.CorrelationGapBlockStabilityFinite017
import MathProofs.CorrelationGapBlockStabilityFinite018
import MathProofs.CorrelationGapBlockStabilityFinite019
import MathProofs.CorrelationGapBlockStabilityFinite020
import MathProofs.CorrelationGapBlockStabilityFinite021
import MathProofs.CorrelationGapBlockStabilityFinite022
import MathProofs.CorrelationGapBlockStabilityFinite023
import MathProofs.CorrelationGapBlockStabilityFinite024
import MathProofs.CorrelationGapBlockStabilityFinite025
import MathProofs.CorrelationGapBlockStabilityFinite026
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite015
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Finset hiding expect
noncomputable section
theorem nearest : SharpNearest 15 sharpK := by
  apply sharp_nearest_from_fixed sharpK (basisMass c w) sharp_stability
  apply basis_attained_optimal (by decide) coeff epos optimum c w
  · intro i; fin_cases i <;> norm_num [w,weights]
  · rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass
  · exact panelGrid_zero counts mass.count_le zero
#print axioms nearest
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite015
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite016
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Finset hiding expect
noncomputable section
theorem nearest : SharpNearest 16 sharpK := by
  apply sharp_nearest_from_fixed sharpK (basisMass c w) sharp_stability
  apply basis_attained_optimal (by decide) coeff epos optimum c w
  · intro i; fin_cases i <;> norm_num [w,weights]
  · rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass
  · exact panelGrid_zero counts mass.count_le zero
#print axioms nearest
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite016
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite017
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Finset hiding expect
noncomputable section
theorem nearest : SharpNearest 17 sharpK := by
  apply sharp_nearest_from_fixed sharpK (basisMass c w) sharp_stability
  apply basis_attained_optimal (by decide) coeff epos optimum c w
  · intro i; fin_cases i <;> norm_num [w,weights]
  · rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass
  · exact panelGrid_zero counts mass.count_le zero
#print axioms nearest
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite017
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite018
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Finset hiding expect
noncomputable section
theorem nearest : SharpNearest 18 sharpK := by
  apply sharp_nearest_from_fixed sharpK (basisMass c w) sharp_stability
  apply basis_attained_optimal (by decide) coeff epos optimum c w
  · intro i; fin_cases i <;> norm_num [w,weights]
  · rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass
  · exact panelGrid_zero counts mass.count_le zero
#print axioms nearest
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite018
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite019
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Finset hiding expect
noncomputable section
theorem nearest : SharpNearest 19 sharpK := by
  apply sharp_nearest_from_fixed sharpK (basisMass c w) sharp_stability
  apply basis_attained_optimal (by decide) coeff epos optimum c w
  · intro i; fin_cases i <;> norm_num [w,weights]
  · rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass
  · exact panelGrid_zero counts mass.count_le zero
#print axioms nearest
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite019
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite020
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Finset hiding expect
noncomputable section
theorem nearest : SharpNearest 20 sharpK := by
  apply sharp_nearest_from_fixed sharpK (basisMass c w) sharp_stability
  apply basis_attained_optimal (by decide) coeff epos optimum c w
  · intro i; fin_cases i <;> norm_num [w,weights]
  · rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass
  · exact panelGrid_zero counts mass.count_le zero
#print axioms nearest
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite020
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite021
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Finset hiding expect
noncomputable section
theorem nearest : SharpNearest 21 sharpK := by
  apply sharp_nearest_from_fixed sharpK (basisMass c w) sharp_stability
  apply basis_attained_optimal (by decide) coeff epos optimum c w
  · intro i; fin_cases i <;> norm_num [w,weights]
  · rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass
  · exact panelGrid_zero counts mass.count_le zero
#print axioms nearest
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite021
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite022
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Finset hiding expect
noncomputable section
theorem nearest : SharpNearest 22 sharpK := by
  apply sharp_nearest_from_fixed sharpK (basisMass c w) sharp_stability
  apply basis_attained_optimal (by decide) coeff epos optimum c w
  · intro i; fin_cases i <;> norm_num [w,weights]
  · rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass
  · exact panelGrid_zero counts mass.count_le zero
#print axioms nearest
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite022
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite023
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Finset hiding expect
noncomputable section
theorem nearest : SharpNearest 23 sharpK := by
  apply sharp_nearest_from_fixed sharpK (basisMass c w) sharp_stability
  apply basis_attained_optimal (by decide) coeff epos optimum c w
  · intro i; fin_cases i <;> norm_num [w,weights]
  · rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass
  · exact panelGrid_zero counts mass.count_le zero
#print axioms nearest
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite023
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite024
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Finset hiding expect
noncomputable section
theorem nearest : SharpNearest 24 sharpK := by
  apply sharp_nearest_from_fixed sharpK (basisMass c w) sharp_stability
  apply basis_attained_optimal (by decide) coeff epos optimum c w
  · intro i; fin_cases i <;> norm_num [w,weights]
  · rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass
  · exact panelGrid_zero counts mass.count_le zero
#print axioms nearest
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite024
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite025
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Finset hiding expect
noncomputable section
theorem nearest : SharpNearest 25 sharpK := by
  apply sharp_nearest_from_fixed sharpK (basisMass c w) sharp_stability
  apply basis_attained_optimal (by decide) coeff epos optimum c w
  · intro i; fin_cases i <;> norm_num [w,weights]
  · rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass
  · exact panelGrid_zero counts mass.count_le zero
#print axioms nearest
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite025
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite026
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Finset hiding expect
noncomputable section
theorem nearest : SharpNearest 26 sharpK := by
  apply sharp_nearest_from_fixed sharpK (basisMass c w) sharp_stability
  apply basis_attained_optimal (by decide) coeff epos optimum c w
  · intro i; fin_cases i <;> norm_num [w,weights]
  · rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass
  · exact panelGrid_zero counts mass.count_le zero
#print axioms nearest
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite026
