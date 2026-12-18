import MathProofs.OrderValueTighterAttach
import MathProofs.TighterCertificate19Part0863
import MathProofs.TighterCertificate19Part0864
namespace OrderValueDyadic
set_option maxHeartbeats 200000000
def JTr1111100 : tightPacketAt 19 4 ![⟨824633720832,1099511627776⟩, ⟨824633720832,1099511627776⟩, ⟨0,549755813888⟩, ⟨0,549755813888⟩, ⟨549755813888,1099511627776⟩, ⟨0,1099511627776⟩, ⟨0,1099511627776⟩, ⟨0,1099511627776⟩] := tightJoinAt ![⟨824633720832,1099511627776⟩, ⟨824633720832,1099511627776⟩, ⟨0,549755813888⟩, ⟨0,549755813888⟩, ⟨549755813888,1099511627776⟩, ⟨0,1099511627776⟩, ⟨0,1099511627776⟩, ⟨0,1099511627776⟩] 2 (by funext i; fin_cases i <;> decide +kernel) (by funext i; fin_cases i <;> decide +kernel) PTr11111000 PTr11111001
end OrderValueDyadic
