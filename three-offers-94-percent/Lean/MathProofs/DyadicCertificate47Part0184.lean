import MathProofs.OrderValueDyadicPackets
namespace OrderValueDyadic
set_option maxRecDepth 16384 in
set_option maxHeartbeats 200000000 in
def Pr1111010100110 : packetAt 47 12 ![⟨824633720832,1099511627776⟩, ⟨824633720832,1099511627776⟩, ⟨0,137438953472⟩, ⟨824633720832,1099511627776⟩, ⟨549755813888,824633720832⟩, ⟨0,1099511627776⟩, ⟨549755813888,1099511627776⟩, ⟨0,549755813888⟩] := ⟨(.branch 0 (.branch 1 (.branch 0 .leaf .leaf) (.branch 0 (.branch 3 .leaf .leaf) (.branch 3 .leaf .leaf))) (.branch 1 (.branch 0 (.branch 1 .leaf .leaf) (.branch 1 .leaf .leaf)) (.branch 0 (.branch 3 .leaf .leaf) (.branch 3 .leaf .leaf)))), by decide +kernel⟩
end OrderValueDyadic
