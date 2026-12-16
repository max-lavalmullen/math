import MathProofs.OrderValueDyadicPackets
namespace OrderValueDyadic
set_option maxRecDepth 16384 in
set_option maxHeartbeats 200000000 in
def Pr111001111111110110 : packetAt 47 12 ![⟨962072674304,1030792151040⟩, ⟨755914244096,824633720832⟩, ⟨412316860416,549755813888⟩, ⟨824633720832,1099511627776⟩, ⟨824633720832,962072674304⟩, ⟨0,1099511627776⟩, ⟨549755813888,1099511627776⟩, ⟨549755813888,1099511627776⟩] := ⟨(.branch 1 (.branch 0 (.branch 2 (.branch 0 .leaf .leaf) (.branch 0 .leaf .leaf)) (.branch 2 (.branch 1 .leaf .leaf) (.branch 1 .leaf .leaf))) (.branch 0 (.branch 2 (.branch 1 (.branch 0 .leaf .leaf) (.branch 0 .leaf .leaf)) (.branch 0 .leaf .leaf)) (.branch 2 (.branch 1 (.branch 0 .leaf .leaf) (.branch 0 .leaf .leaf)) (.branch 1 .leaf .leaf)))), by decide +kernel⟩
end OrderValueDyadic
