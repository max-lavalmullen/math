import MathProofs.OrderValueTighterPackets
namespace OrderValueDyadic
set_option maxRecDepth 16384 in
set_option maxHeartbeats 200000000 in
def PTr111110100010 : tightPacketAt 19 4 ![⟨824633720832,1099511627776⟩, ⟨824633720832,1099511627776⟩, ⟨0,274877906944⟩, ⟨549755813888,824633720832⟩, ⟨824633720832,1099511627776⟩, ⟨0,1099511627776⟩, ⟨0,549755813888⟩, ⟨0,549755813888⟩] := ⟨(.branch 7 (.branch 0 .leaf (.branch 1 .leaf .leaf)) (.branch 1 (.branch 0 .leaf (.branch 2 .leaf .leaf)) (.branch 0 (.branch 2 .leaf (.branch 3 .leaf .leaf)) (.branch 2 .leaf (.branch 0 .leaf .leaf))))), by decide +kernel⟩
end OrderValueDyadic
