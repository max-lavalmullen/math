import MathProofs.CorrelationGapBlockExceptionSegment
import MathProofs.CorrelationGapBlockExceptionCertAll
import MathProofs.CorrelationGapBlockExceptionWitness
import MathProofs.CorrelationGapBlockNearestOptimal
namespace MathProofs.CorrelationGapBlockGridReduction.Small12
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
noncomputable section
def actualCertSystem:CertSystem:=⟨certs,certs_grid,certs_meta,singleIndex,pairIndex,single_ok,pair_ok⟩
theorem exceptional_upper(q:Law (Ground 3 12))(hq:IsPI q (fun _=>1/3)):
    ∃q':Law (Ground 3 12),IsPI q' (fun _=>1/3)∧expect q' coverage=threeOpt 12∧
      tvDistance (gridProb q) (gridProb q')≤(29744/7)*(threeOpt 12-expect q coverage):=exceptional_upper_generic actualCertSystem q hq
theorem exceptional_nearest:SharpNearest 12 (29744/7):=
  ⟨exceptional_upper,exceptional_lower⟩
#print axioms exceptional_nearest
end
end MathProofs.CorrelationGapBlockGridReduction.Small12
