import MathProofs.OrderValueTighterPackets
namespace OrderValueDyadic
set_option maxRecDepth 16384 in
set_option maxHeartbeats 200000000 in
def PTr1101101111010 : tightPacketAt 19 4 ![⟨687194767360,824633720832⟩, ⟨824633720832,1099511627776⟩, ⟨274877906944,549755813888⟩, ⟨824633720832,1099511627776⟩, ⟨549755813888,824633720832⟩, ⟨0,1099511627776⟩, ⟨549755813888,1099511627776⟩, ⟨0,549755813888⟩] := ⟨(.branch 5 (.branch 1 (.branch 2 (.branch 5 .leaf .leaf) .leaf) (.branch 0 (.branch 2 .leaf .leaf) (.branch 2 (.branch 3 .leaf .leaf) (.branch 5 .leaf .leaf)))) (.branch 1 (.branch 0 (.branch 2 .leaf .leaf) (.branch 2 (.branch 1 .leaf .leaf) (.branch 1 .leaf (.branch 5 .leaf .leaf)))) (.branch 2 (.branch 0 (.branch 3 .leaf .leaf) (.branch 3 (.branch 1 .leaf .leaf) (.branch 1 .leaf .leaf))) (.branch 0 (.branch 1 .leaf (.branch 3 .leaf .leaf)) (.branch 1 (.branch 3 .leaf .leaf) (.branch 3 .leaf .leaf)))))), by decide +kernel⟩
end OrderValueDyadic
