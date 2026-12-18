import MathProofs.OrderValueTighterPackets
namespace OrderValueDyadic
set_option maxRecDepth 16384 in
set_option maxHeartbeats 200000000 in
def PTr1110110011111011000 : tightPacketAt 19 4 ![⟨824633720832,893353197568⟩, ⟨687194767360,755914244096⟩, ⟨137438953472,274877906944⟩, ⟨962072674304,1099511627776⟩, ⟨824633720832,962072674304⟩, ⟨0,1099511627776⟩, ⟨549755813888,1099511627776⟩, ⟨549755813888,1099511627776⟩] := ⟨(.branch 0 (.branch 1 (.branch 2 .leaf .leaf) (.branch 2 (.branch 3 .leaf .leaf) (.branch 5 .leaf .leaf))) (.branch 7 (.branch 2 .leaf .leaf) (.branch 1 (.branch 2 (.branch 3 (.branch 5 .leaf .leaf) (.branch 5 .leaf .leaf)) (.branch 3 .leaf .leaf)) (.branch 6 .leaf (.branch 3 (.branch 2 .leaf .leaf) (.branch 0 .leaf .leaf)))))), by decide +kernel⟩
end OrderValueDyadic
