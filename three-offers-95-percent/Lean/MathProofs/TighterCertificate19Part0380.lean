import MathProofs.OrderValueTighterPackets
namespace OrderValueDyadic
set_option maxRecDepth 16384 in
set_option maxHeartbeats 200000000 in
def PTr111011001111011110010 : tightPacketAt 19 4 ![⟨962072674304,1030792151040⟩, ⟨618475290624,687194767360⟩, ⟨137438953472,274877906944⟩, ⟨824633720832,962072674304⟩, ⟨962072674304,1099511627776⟩, ⟨0,1099511627776⟩, ⟨824633720832,1099511627776⟩, ⟨549755813888,824633720832⟩] := ⟨(.branch 1 (.branch 2 (.branch 0 .leaf (.branch 7 .leaf .leaf)) (.branch 0 .leaf .leaf)) (.branch 2 (.branch 7 .leaf (.branch 0 (.branch 1 .leaf (.branch 3 .leaf .leaf)) (.branch 1 .leaf (.branch 2 .leaf .leaf)))) (.branch 0 (.branch 5 .leaf .leaf) (.branch 2 .leaf .leaf)))), by decide +kernel⟩
end OrderValueDyadic
