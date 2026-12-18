import MathProofs.OrderValueTighterPackets
namespace OrderValueDyadic
set_option maxRecDepth 16384 in
set_option maxHeartbeats 200000000 in
def PTr11101100110110010 : tightPacketAt 19 4 ![⟨824633720832,962072674304⟩, ⟨687194767360,824633720832⟩, ⟨0,137438953472⟩, ⟨687194767360,824633720832⟩, ⟨824633720832,962072674304⟩, ⟨0,1099511627776⟩, ⟨549755813888,1099511627776⟩, ⟨549755813888,1099511627776⟩] := ⟨(.branch 1 (.branch 0 (.branch 2 .leaf .leaf) (.branch 2 (.branch 0 .leaf .leaf) .leaf)) (.branch 7 (.branch 0 .leaf .leaf) (.branch 0 (.branch 2 (.branch 0 .leaf (.branch 1 .leaf .leaf)) (.branch 0 .leaf .leaf)) (.branch 6 .leaf (.branch 2 (.branch 0 (.branch 1 .leaf (.branch 2 .leaf .leaf)) (.branch 1 .leaf (.branch 2 .leaf .leaf))) (.branch 0 .leaf (.branch 1 .leaf .leaf))))))), by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 200000000 in
def PTr111011001101100110 : tightPacketAt 19 4 ![⟨824633720832,962072674304⟩, ⟨687194767360,824633720832⟩, ⟨0,137438953472⟩, ⟨687194767360,824633720832⟩, ⟨962072674304,1099511627776⟩, ⟨0,1099511627776⟩, ⟨549755813888,1099511627776⟩, ⟨549755813888,824633720832⟩] := ⟨(.branch 6 (.branch 0 .leaf (.branch 1 .leaf .leaf)) (.branch 1 (.branch 0 (.branch 2 .leaf .leaf) (.branch 2 (.branch 0 .leaf .leaf) (.branch 0 .leaf .leaf))) (.branch 0 (.branch 2 (.branch 0 .leaf (.branch 1 .leaf (.branch 3 .leaf .leaf))) (.branch 0 .leaf (.branch 5 .leaf .leaf))) (.branch 2 (.branch 3 .leaf (.branch 7 (.branch 0 .leaf .leaf) (.branch 6 (.branch 0 .leaf .leaf) (.branch 1 (.branch 0 .leaf .leaf) (.branch 0 .leaf (.branch 3 .leaf .leaf)))))) (.branch 1 (.branch 0 .leaf .leaf) (.branch 0 .leaf (.branch 2 .leaf .leaf))))))), by decide +kernel⟩
end OrderValueDyadic
