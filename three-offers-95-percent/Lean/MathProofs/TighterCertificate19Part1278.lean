import MathProofs.OrderValueTighterPackets
namespace OrderValueDyadic
set_option maxRecDepth 16384 in
set_option maxHeartbeats 200000000 in
def PTr11111011111001100100 : tightPacketAt 19 4 ![⟨858993459200,893353197568⟩, ⟨824633720832,893353197568⟩, ⟨274877906944,412316860416⟩, ⟨962072674304,1099511627776⟩, ⟨824633720832,962072674304⟩, ⟨0,1099511627776⟩, ⟨549755813888,1099511627776⟩, ⟨549755813888,1099511627776⟩] := ⟨(.branch 1 (.branch 7 (.branch 2 .leaf .leaf) (.branch 6 (.branch 3 .leaf .leaf) (.branch 3 (.branch 0 .leaf .leaf) (.branch 0 .leaf .leaf)))) (.branch 7 (.branch 3 (.branch 5 .leaf .leaf) .leaf) (.branch 6 (.branch 3 (.branch 2 .leaf .leaf) (.branch 2 .leaf .leaf)) (.branch 3 (.branch 0 .leaf .leaf) (.branch 0 .leaf (.branch 6 .leaf .leaf)))))), by decide +kernel⟩
end OrderValueDyadic
