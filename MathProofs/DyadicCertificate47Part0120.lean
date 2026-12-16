import MathProofs.OrderValueDyadicPackets
namespace OrderValueDyadic
set_option maxRecDepth 16384 in
set_option maxHeartbeats 200000000 in
def Pr11100111111101110 : packetAt 47 12 ![⟨1030792151040,1099511627776⟩, ⟨755914244096,824633720832⟩, ⟨274877906944,412316860416⟩, ⟨824633720832,1099511627776⟩, ⟨824633720832,1099511627776⟩, ⟨0,1099511627776⟩, ⟨0,549755813888⟩, ⟨549755813888,1099511627776⟩] := ⟨(.branch 3 (.branch 2 .leaf .leaf) (.branch 1 (.branch 2 (.branch 0 .leaf .leaf) (.branch 0 .leaf .leaf)) (.branch 2 (.branch 0 .leaf (.branch 1 .leaf .leaf)) (.branch 0 .leaf .leaf)))), by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 200000000 in
def Pr1110011111110111100 : packetAt 47 12 ![⟨1030792151040,1099511627776⟩, ⟨755914244096,790273982464⟩, ⟨274877906944,412316860416⟩, ⟨824633720832,1099511627776⟩, ⟨824633720832,962072674304⟩, ⟨0,1099511627776⟩, ⟨549755813888,1099511627776⟩, ⟨549755813888,1099511627776⟩] := ⟨(.branch 2 (.branch 0 (.branch 7 .leaf (.branch 4 .leaf (.branch 1 (.branch 0 .leaf .leaf) (.branch 0 (.branch 2 .leaf .leaf) (.branch 2 .leaf .leaf))))) (.branch 7 .leaf (.branch 4 .leaf (.branch 1 (.branch 0 .leaf .leaf) (.branch 0 (.branch 2 .leaf .leaf) (.branch 2 .leaf .leaf)))))) (.branch 0 (.branch 1 (.branch 0 .leaf .leaf) (.branch 0 .leaf .leaf)) (.branch 1 (.branch 0 .leaf .leaf) (.branch 0 .leaf .leaf)))), by decide +kernel⟩
end OrderValueDyadic
