import MathProofs.OrderValueTighterPackets
namespace OrderValueDyadic
set_option maxRecDepth 16384 in
set_option maxHeartbeats 200000000 in
def PTr1111111101100100 : tightPacketAt 19 4 ![⟨824633720832,893353197568⟩, ⟨1030792151040,1099511627776⟩, ⟨824633720832,962072674304⟩, ⟨549755813888,1099511627776⟩, ⟨549755813888,824633720832⟩, ⟨549755813888,1099511627776⟩, ⟨0,549755813888⟩, ⟨0,1099511627776⟩] := ⟨(.branch 3 (.branch 3 .leaf (.branch 4 .leaf .leaf)) (.branch 2 (.branch 0 (.branch 3 (.branch 5 .leaf .leaf) (.branch 1 .leaf .leaf)) (.branch 1 (.branch 3 .leaf (.branch 5 .leaf .leaf)) (.branch 3 .leaf (.branch 5 .leaf .leaf)))) (.branch 0 (.branch 1 .leaf (.branch 5 .leaf .leaf)) (.branch 1 (.branch 5 .leaf .leaf) (.branch 3 .leaf .leaf))))), by decide +kernel⟩
end OrderValueDyadic
