import MathProofs.CorrelationGapBlockGridData12
import MathProofs.CorrelationGapBlockGridActual
namespace MathProofs.CorrelationGapBlockGridReduction.Case12
open MathProofs.CorrelationGapBlockGridReduction
open MathProofs.CorrelationGapBlock
open Finset
noncomputable section
theorem optimum (n:ℕ):threeOpt (size n)=exactGridValue (size n) (coeff n):=by
  have C:=cert n
  have M:=moments n
  have H:RawMassCert (size n) (counts n) (weights n) (mass n):=by
    refine ⟨?_,counts_le n,weight_nonneg n,mass_positive n,M.1,?_,?_,?_⟩
    · unfold size;omega
    · exact M.2.1
    · exact M.2.2.1
    · exact M.2.2.2
  exact exact_from_grid_mass C.epos (cert_grid C) H (zeros n)
#print axioms optimum
end
end MathProofs.CorrelationGapBlockGridReduction.Case12
