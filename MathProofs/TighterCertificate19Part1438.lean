import MathProofs.OrderValueTighterPackets
namespace OrderValueDyadic
set_option maxRecDepth 16384 in
set_option maxHeartbeats 200000000 in
def PTr11111100011010 : tightPacketAt 19 4 ![⟨824633720832,962072674304⟩, ⟨962072674304,1099511627776⟩, ⟨549755813888,824633720832⟩, ⟨0,274877906944⟩, ⟨549755813888,824633720832⟩, ⟨549755813888,1099511627776⟩, ⟨0,1099511627776⟩, ⟨549755813888,1099511627776⟩] := ⟨(.branch 4 (.branch 3 (.branch 0 .leaf .leaf) (.branch 0 .leaf .leaf)) (.branch 3 (.branch 2 (.branch 0 .leaf (.branch 1 .leaf .leaf)) (.branch 1 (.branch 0 (.branch 2 .leaf .leaf) (.branch 0 .leaf (.branch 5 .leaf .leaf))) (.branch 0 (.branch 0 .leaf (.branch 5 .leaf .leaf)) (.branch 0 (.branch 2 .leaf .leaf) (.branch 2 (.branch 5 .leaf .leaf) (.branch 5 .leaf .leaf)))))) (.branch 2 (.branch 0 .leaf .leaf) (.branch 1 (.branch 0 (.branch 3 .leaf .leaf) (.branch 3 .leaf .leaf)) (.branch 0 (.branch 0 .leaf (.branch 5 .leaf .leaf)) (.branch 3 (.branch 0 .leaf (.branch 2 .leaf .leaf)) (.branch 0 .leaf .leaf))))))), by decide +kernel⟩
end OrderValueDyadic
