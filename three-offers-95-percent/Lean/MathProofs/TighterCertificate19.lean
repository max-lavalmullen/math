import MathProofs.OrderValueTighterAttach
import MathProofs.TighterCertificate19Joinr
namespace OrderValueDyadic
set_option maxHeartbeats 200000000
def complete19 : tightPacketAt 19 4 unit :=
tightRelocate (by funext i; fin_cases i <;> decide +kernel) JTr
#print axioms complete19
end OrderValueDyadic
