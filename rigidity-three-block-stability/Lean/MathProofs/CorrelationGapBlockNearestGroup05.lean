import MathProofs.CorrelationGapBlockNearestOptimal
import MathProofs.CorrelationGapBlockStabilityFinite063
import MathProofs.CorrelationGapBlockStabilityFinite064
import MathProofs.CorrelationGapBlockStabilityFinite065
import MathProofs.CorrelationGapBlockStabilityFinite066
import MathProofs.CorrelationGapBlockStabilityFinite067
import MathProofs.CorrelationGapBlockStabilityFinite068
import MathProofs.CorrelationGapBlockStabilityFinite069
import MathProofs.CorrelationGapBlockStabilityFinite070
import MathProofs.CorrelationGapBlockStabilityFinite071
import MathProofs.CorrelationGapBlockStabilityFinite083
import MathProofs.CorrelationGapBlockStabilityFinite104
import MathProofs.CorrelationGapBlockStabilityFinite125
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite063
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Finset hiding expect
noncomputable section
theorem nearest : SharpNearest 63 sharpK := by
  apply sharp_nearest_from_fixed sharpK (basisMass c w) sharp_stability
  apply basis_attained_optimal (by decide) coeff epos optimum c w
  · intro i; fin_cases i <;> norm_num [w,weights]
  · rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass
  · exact panelGrid_zero counts mass.count_le zero
#print axioms nearest
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite063
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite064
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Finset hiding expect
noncomputable section
theorem nearest : SharpNearest 64 sharpK := by
  apply sharp_nearest_from_fixed sharpK (basisMass c w) sharp_stability
  apply basis_attained_optimal (by decide) coeff epos optimum c w
  · intro i; fin_cases i <;> norm_num [w,weights]
  · rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass
  · exact panelGrid_zero counts mass.count_le zero
#print axioms nearest
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite064
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite065
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Finset hiding expect
noncomputable section
theorem nearest : SharpNearest 65 sharpK := by
  apply sharp_nearest_from_fixed sharpK (basisMass c w) sharp_stability
  apply basis_attained_optimal (by decide) coeff epos optimum c w
  · intro i; fin_cases i <;> norm_num [w,weights]
  · rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass
  · exact panelGrid_zero counts mass.count_le zero
#print axioms nearest
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite065
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite066
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Finset hiding expect
noncomputable section
theorem nearest : SharpNearest 66 sharpK := by
  apply sharp_nearest_from_fixed sharpK (basisMass c w) sharp_stability
  apply basis_attained_optimal (by decide) coeff epos optimum c w
  · intro i; fin_cases i <;> norm_num [w,weights]
  · rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass
  · exact panelGrid_zero counts mass.count_le zero
#print axioms nearest
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite066
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite067
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Finset hiding expect
noncomputable section
theorem nearest : SharpNearest 67 sharpK := by
  apply sharp_nearest_from_fixed sharpK (basisMass c w) sharp_stability
  apply basis_attained_optimal (by decide) coeff epos optimum c w
  · intro i; fin_cases i <;> norm_num [w,weights]
  · rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass
  · exact panelGrid_zero counts mass.count_le zero
#print axioms nearest
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite067
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite068
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Finset hiding expect
noncomputable section
theorem nearest : SharpNearest 68 sharpK := by
  apply sharp_nearest_from_fixed sharpK (basisMass c w) sharp_stability
  apply basis_attained_optimal (by decide) coeff epos optimum c w
  · intro i; fin_cases i <;> norm_num [w,weights]
  · rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass
  · exact panelGrid_zero counts mass.count_le zero
#print axioms nearest
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite068
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite069
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Finset hiding expect
noncomputable section
theorem nearest : SharpNearest 69 sharpK := by
  apply sharp_nearest_from_fixed sharpK (basisMass c w) sharp_stability
  apply basis_attained_optimal (by decide) coeff epos optimum c w
  · intro i; fin_cases i <;> norm_num [w,weights]
  · rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass
  · exact panelGrid_zero counts mass.count_le zero
#print axioms nearest
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite069
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite070
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Finset hiding expect
noncomputable section
theorem nearest : SharpNearest 70 sharpK := by
  apply sharp_nearest_from_fixed sharpK (basisMass c w) sharp_stability
  apply basis_attained_optimal (by decide) coeff epos optimum c w
  · intro i; fin_cases i <;> norm_num [w,weights]
  · rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass
  · exact panelGrid_zero counts mass.count_le zero
#print axioms nearest
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite070
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite071
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Finset hiding expect
noncomputable section
theorem nearest : SharpNearest 71 sharpK := by
  apply sharp_nearest_from_fixed sharpK (basisMass c w) sharp_stability
  apply basis_attained_optimal (by decide) coeff epos optimum c w
  · intro i; fin_cases i <;> norm_num [w,weights]
  · rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass
  · exact panelGrid_zero counts mass.count_le zero
#print axioms nearest
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite071
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite083
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Finset hiding expect
noncomputable section
theorem nearest : SharpNearest 83 sharpK := by
  apply sharp_nearest_from_fixed sharpK (basisMass c w) sharp_stability
  apply basis_attained_optimal (by decide) coeff epos optimum c w
  · intro i; fin_cases i <;> norm_num [w,weights]
  · rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass
  · exact panelGrid_zero counts mass.count_le zero
#print axioms nearest
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite083
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite104
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Finset hiding expect
noncomputable section
theorem nearest : SharpNearest 104 sharpK := by
  apply sharp_nearest_from_fixed sharpK (basisMass c w) sharp_stability
  apply basis_attained_optimal (by decide) coeff epos optimum c w
  · intro i; fin_cases i <;> norm_num [w,weights]
  · rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass
  · exact panelGrid_zero counts mass.count_le zero
#print axioms nearest
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite104
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite125
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Finset hiding expect
noncomputable section
theorem nearest : SharpNearest 125 sharpK := by
  apply sharp_nearest_from_fixed sharpK (basisMass c w) sharp_stability
  apply basis_attained_optimal (by decide) coeff epos optimum c w
  · intro i; fin_cases i <;> norm_num [w,weights]
  · rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass
  · exact panelGrid_zero counts mass.count_le zero
#print axioms nearest
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite125
