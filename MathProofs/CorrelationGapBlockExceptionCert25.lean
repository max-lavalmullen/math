import MathProofs.CorrelationGapBlockExceptionCertData
namespace MathProofs.CorrelationGapBlockGridReduction.Small12
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def cert200:IntCert:=⟨2,![1,-1,1,-1,1],![1,0,0,0,0],1⟩
theorem cert200_grid:checkGrid cert200=true:=by decide
theorem cert200_meta:checkMeta cert200=true:=by decide
def cert201:IntCert:=⟨36288,![18144,-18144,18144,18144,-18144],![10080,1400,-56,-126,149],17696⟩
theorem cert201_grid:checkGrid cert201=true:=by decide
theorem cert201_meta:checkMeta cert201=true:=by decide
def cert202:IntCert:=⟨2,![1,-1,1,1,1],![1,0,0,0,0],1⟩
theorem cert202_grid:checkGrid cert202=true:=by decide
theorem cert202_meta:checkMeta cert202=true:=by decide
def cert203:IntCert:=⟨21384,![10692,-4932,-4932,4932,-10692],![167868,-19120,184,996,965],-3460⟩
theorem cert203_grid:checkGrid cert203=true:=by decide
theorem cert203_meta:checkMeta cert203=true:=by decide
def cert204:IntCert:=⟨444,![222,-102,-102,102,-102],![3498,-400,4,21,20],-70⟩
theorem cert204_grid:checkGrid cert204=true:=by decide
theorem cert204_meta:checkMeta cert204=true:=by decide
def cert205:IntCert:=⟨42912,![21456,-9792,-9792,9792,9792],![340128,-39152,416,2082,1927],-6464⟩
theorem cert205_grid:checkGrid cert205=true:=by decide
theorem cert205_meta:checkMeta cert205=true:=by decide
def cert206:IntCert:=⟨1584,![792,-360,-360,360,792],![12600,-1456,16,78,71],-232⟩
theorem cert206_grid:checkGrid cert206=true:=by decide
theorem cert206_meta:checkMeta cert206=true:=by decide
def cert207:IntCert:=⟨3168,![1584,-432,432,1584,1584],![21168,-2320,16,132,125],560⟩
theorem cert207_grid:checkGrid cert207=true:=by decide
theorem cert207_meta:checkMeta cert207=true:=by decide
end MathProofs.CorrelationGapBlockGridReduction.Small12
