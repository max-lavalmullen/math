import MathProofs.CorrelationGapBlockExceptionCertData
namespace MathProofs.CorrelationGapBlockGridReduction.Small12
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def cert240:IntCert:=⟨2,![1,1,1,-1,1],![1,0,0,0,0],1⟩
theorem cert240_grid:checkGrid cert240=true:=by decide
theorem cert240_meta:checkMeta cert240=true:=by decide
def cert241:IntCert:=⟨36288,![18144,18144,18144,18144,-18144],![10080,1400,-56,-126,149],17696⟩
theorem cert241_grid:checkGrid cert241=true:=by decide
theorem cert241_meta:checkMeta cert241=true:=by decide
def cert242:IntCert:=⟨2,![1,1,1,1,1],![1,0,0,0,0],1⟩
theorem cert242_grid:checkGrid cert242=true:=by decide
theorem cert242_meta:checkMeta cert242=true:=by decide
end MathProofs.CorrelationGapBlockGridReduction.Small12
