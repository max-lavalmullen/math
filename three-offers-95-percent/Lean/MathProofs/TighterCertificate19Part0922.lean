import MathProofs.OrderValueTighterPackets
namespace OrderValueDyadic
set_option maxRecDepth 16384 in
set_option maxHeartbeats 200000000 in
def PTr111110100111101100 : tightPacketAt 19 4 ![⟨824633720832,893353197568⟩, ⟨962072674304,1099511627776⟩, ⟨137438953472,274877906944⟩, ⟨824633720832,1099511627776⟩, ⟨824633720832,1099511627776⟩, ⟨0,1099511627776⟩, ⟨274877906944,549755813888⟩, ⟨549755813888,824633720832⟩] := ⟨(.branch 3 (.branch 1 (.branch 2 (.branch 0 .leaf .leaf) (.branch 0 .leaf .leaf)) (.branch 4 .leaf (.branch 2 (.branch 0 (.branch 1 .leaf .leaf) (.branch 1 .leaf .leaf)) (.branch 0 .leaf (.branch 1 .leaf .leaf))))) (.branch 4 (.branch 1 (.branch 3 .leaf .leaf) (.branch 0 .leaf (.branch 2 .leaf .leaf))) (.branch 1 (.branch 0 (.branch 1 .leaf .leaf) (.branch 1 (.branch 2 .leaf .leaf) (.branch 3 (.branch 5 .leaf .leaf) .leaf))) (.branch 0 (.branch 1 (.branch 2 .leaf .leaf) (.branch 2 .leaf .leaf)) (.branch 1 (.branch 3 (.branch 2 .leaf .leaf) .leaf) (.branch 3 (.branch 0 .leaf .leaf) .leaf)))))), by decide +kernel⟩
end OrderValueDyadic
