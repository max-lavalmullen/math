import MathProofs.DyadicCertificate47Joinr
import MathProofs.OrderValueDyadicAttach
namespace OrderValueDyadic
set_option maxHeartbeats 200000000
def complete47 : packetAt 47 12 unit :=
relocate (by funext i; fin_cases i <;> decide +kernel) Jr
#print axioms complete47
end OrderValueDyadic
