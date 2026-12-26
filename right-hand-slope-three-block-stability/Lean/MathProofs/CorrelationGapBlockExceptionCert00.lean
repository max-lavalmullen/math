import MathProofs.CorrelationGapBlockExceptionCertData
namespace MathProofs.CorrelationGapBlockGridReduction.Small12
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def cert000:IntCert:=⟨6,![-3,-3,-3,-3,-3],![-3,0,0,0,1],-3⟩
theorem cert000_grid:checkGrid cert000=true:=by decide
theorem cert000_meta:checkMeta cert000=true:=by decide
def cert001:IntCert:=⟨19584,![-9792,-9792,-9792,-9792,9792],![-5472,-752,32,66,3253],-9536⟩
theorem cert001_grid:checkGrid cert001=true:=by decide
theorem cert001_meta:checkMeta cert001=true:=by decide
def cert002:IntCert:=⟨816,![-408,-408,-408,408,-408],![13992,-1600,16,84,65],-280⟩
theorem cert002_grid:checkGrid cert002=true:=by decide
theorem cert002_meta:checkMeta cert002=true:=by decide
def cert003:IntCert:=⟨39168,![-19584,-19584,-19584,19584,19584],![680256,-78304,832,4164,3125],-12928⟩
theorem cert003_grid:checkGrid cert003=true:=by decide
theorem cert003_meta:checkMeta cert003=true:=by decide
def cert004:IntCert:=⟨27360,![-13680,-13680,-13536,-13680,13536],![-10080,-760,40,78,4571],-13216⟩
theorem cert004_grid:checkGrid cert004=true:=by decide
theorem cert004_meta:checkMeta cert004=true:=by decide
def cert005:IntCert:=⟨27216,![-13608,-13608,-13464,-13608,13608],![-10008,-760,40,78,4547],-13144⟩
theorem cert005_grid:checkGrid cert005=true:=by decide
theorem cert005_meta:checkMeta cert005=true:=by decide
def cert006:IntCert:=⟨2160,![-1080,-1080,72,-72,-1080],![-2520,304,-16,-6,217],-56⟩
theorem cert006_grid:checkGrid cert006=true:=by decide
theorem cert006_meta:checkMeta cert006=true:=by decide
def cert007:IntCert:=⟨4176,![-2088,-2088,144,-144,-144],![-4608,532,-28,-6,421],-80⟩
theorem cert007_grid:checkGrid cert007=true:=by decide
theorem cert007_meta:checkMeta cert007=true:=by decide
end MathProofs.CorrelationGapBlockGridReduction.Small12
