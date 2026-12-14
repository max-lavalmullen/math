import MathProofs.SequentialDyadicLattice256LiteralGroup00
import MathProofs.SequentialDyadicLattice256LiteralGroup01
import MathProofs.SequentialDyadicLattice256LiteralGroup02
import MathProofs.SequentialDyadicLattice256LiteralGroup03
import MathProofs.SequentialDyadicLattice256LiteralGroup04
import MathProofs.SequentialDyadicLattice256LiteralGroup05
import MathProofs.SequentialDyadicLattice256LiteralGroup06
import MathProofs.SequentialDyadicLattice256LiteralGroup07
import MathProofs.SequentialDyadicLattice256LiteralGroup08
import MathProofs.SequentialDyadicLattice256LiteralGroup09
import MathProofs.SequentialDyadicLattice256LiteralGroup10
import MathProofs.SequentialDyadicLattice256LiteralGroup11
import MathProofs.SequentialDyadicLattice256LiteralGroup12
import MathProofs.SequentialDyadicLattice256LiteralGroup13
import MathProofs.SequentialDyadicLattice256LiteralGroup14
import MathProofs.SequentialDyadicLattice256LiteralGroup15

namespace MathProofs.SequentialRobustLearning
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 50000000

private theorem pos256 : lattice256Literal.positiveUnit = lattice256Table.positiveUnit := by decide +kernel
private theorem neg256 : lattice256Literal.negativeUnit = lattice256Table.negativeUnit := by decide +kernel
private theorem residue256 (r : Fin 256) : lattice256Literal.residue r = lattice256Table.residue r := by
  fin_cases r
  · exact lattice256entry000
  · exact lattice256entry001
  · exact lattice256entry002
  · exact lattice256entry003
  · exact lattice256entry004
  · exact lattice256entry005
  · exact lattice256entry006
  · exact lattice256entry007
  · exact lattice256entry008
  · exact lattice256entry009
  · exact lattice256entry010
  · exact lattice256entry011
  · exact lattice256entry012
  · exact lattice256entry013
  · exact lattice256entry014
  · exact lattice256entry015
  · exact lattice256entry016
  · exact lattice256entry017
  · exact lattice256entry018
  · exact lattice256entry019
  · exact lattice256entry020
  · exact lattice256entry021
  · exact lattice256entry022
  · exact lattice256entry023
  · exact lattice256entry024
  · exact lattice256entry025
  · exact lattice256entry026
  · exact lattice256entry027
  · exact lattice256entry028
  · exact lattice256entry029
  · exact lattice256entry030
  · exact lattice256entry031
  · exact lattice256entry032
  · exact lattice256entry033
  · exact lattice256entry034
  · exact lattice256entry035
  · exact lattice256entry036
  · exact lattice256entry037
  · exact lattice256entry038
  · exact lattice256entry039
  · exact lattice256entry040
  · exact lattice256entry041
  · exact lattice256entry042
  · exact lattice256entry043
  · exact lattice256entry044
  · exact lattice256entry045
  · exact lattice256entry046
  · exact lattice256entry047
  · exact lattice256entry048
  · exact lattice256entry049
  · exact lattice256entry050
  · exact lattice256entry051
  · exact lattice256entry052
  · exact lattice256entry053
  · exact lattice256entry054
  · exact lattice256entry055
  · exact lattice256entry056
  · exact lattice256entry057
  · exact lattice256entry058
  · exact lattice256entry059
  · exact lattice256entry060
  · exact lattice256entry061
  · exact lattice256entry062
  · exact lattice256entry063
  · exact lattice256entry064
  · exact lattice256entry065
  · exact lattice256entry066
  · exact lattice256entry067
  · exact lattice256entry068
  · exact lattice256entry069
  · exact lattice256entry070
  · exact lattice256entry071
  · exact lattice256entry072
  · exact lattice256entry073
  · exact lattice256entry074
  · exact lattice256entry075
  · exact lattice256entry076
  · exact lattice256entry077
  · exact lattice256entry078
  · exact lattice256entry079
  · exact lattice256entry080
  · exact lattice256entry081
  · exact lattice256entry082
  · exact lattice256entry083
  · exact lattice256entry084
  · exact lattice256entry085
  · exact lattice256entry086
  · exact lattice256entry087
  · exact lattice256entry088
  · exact lattice256entry089
  · exact lattice256entry090
  · exact lattice256entry091
  · exact lattice256entry092
  · exact lattice256entry093
  · exact lattice256entry094
  · exact lattice256entry095
  · exact lattice256entry096
  · exact lattice256entry097
  · exact lattice256entry098
  · exact lattice256entry099
  · exact lattice256entry100
  · exact lattice256entry101
  · exact lattice256entry102
  · exact lattice256entry103
  · exact lattice256entry104
  · exact lattice256entry105
  · exact lattice256entry106
  · exact lattice256entry107
  · exact lattice256entry108
  · exact lattice256entry109
  · exact lattice256entry110
  · exact lattice256entry111
  · exact lattice256entry112
  · exact lattice256entry113
  · exact lattice256entry114
  · exact lattice256entry115
  · exact lattice256entry116
  · exact lattice256entry117
  · exact lattice256entry118
  · exact lattice256entry119
  · exact lattice256entry120
  · exact lattice256entry121
  · exact lattice256entry122
  · exact lattice256entry123
  · exact lattice256entry124
  · exact lattice256entry125
  · exact lattice256entry126
  · exact lattice256entry127
  · exact lattice256entry128
  · exact lattice256entry129
  · exact lattice256entry130
  · exact lattice256entry131
  · exact lattice256entry132
  · exact lattice256entry133
  · exact lattice256entry134
  · exact lattice256entry135
  · exact lattice256entry136
  · exact lattice256entry137
  · exact lattice256entry138
  · exact lattice256entry139
  · exact lattice256entry140
  · exact lattice256entry141
  · exact lattice256entry142
  · exact lattice256entry143
  · exact lattice256entry144
  · exact lattice256entry145
  · exact lattice256entry146
  · exact lattice256entry147
  · exact lattice256entry148
  · exact lattice256entry149
  · exact lattice256entry150
  · exact lattice256entry151
  · exact lattice256entry152
  · exact lattice256entry153
  · exact lattice256entry154
  · exact lattice256entry155
  · exact lattice256entry156
  · exact lattice256entry157
  · exact lattice256entry158
  · exact lattice256entry159
  · exact lattice256entry160
  · exact lattice256entry161
  · exact lattice256entry162
  · exact lattice256entry163
  · exact lattice256entry164
  · exact lattice256entry165
  · exact lattice256entry166
  · exact lattice256entry167
  · exact lattice256entry168
  · exact lattice256entry169
  · exact lattice256entry170
  · exact lattice256entry171
  · exact lattice256entry172
  · exact lattice256entry173
  · exact lattice256entry174
  · exact lattice256entry175
  · exact lattice256entry176
  · exact lattice256entry177
  · exact lattice256entry178
  · exact lattice256entry179
  · exact lattice256entry180
  · exact lattice256entry181
  · exact lattice256entry182
  · exact lattice256entry183
  · exact lattice256entry184
  · exact lattice256entry185
  · exact lattice256entry186
  · exact lattice256entry187
  · exact lattice256entry188
  · exact lattice256entry189
  · exact lattice256entry190
  · exact lattice256entry191
  · exact lattice256entry192
  · exact lattice256entry193
  · exact lattice256entry194
  · exact lattice256entry195
  · exact lattice256entry196
  · exact lattice256entry197
  · exact lattice256entry198
  · exact lattice256entry199
  · exact lattice256entry200
  · exact lattice256entry201
  · exact lattice256entry202
  · exact lattice256entry203
  · exact lattice256entry204
  · exact lattice256entry205
  · exact lattice256entry206
  · exact lattice256entry207
  · exact lattice256entry208
  · exact lattice256entry209
  · exact lattice256entry210
  · exact lattice256entry211
  · exact lattice256entry212
  · exact lattice256entry213
  · exact lattice256entry214
  · exact lattice256entry215
  · exact lattice256entry216
  · exact lattice256entry217
  · exact lattice256entry218
  · exact lattice256entry219
  · exact lattice256entry220
  · exact lattice256entry221
  · exact lattice256entry222
  · exact lattice256entry223
  · exact lattice256entry224
  · exact lattice256entry225
  · exact lattice256entry226
  · exact lattice256entry227
  · exact lattice256entry228
  · exact lattice256entry229
  · exact lattice256entry230
  · exact lattice256entry231
  · exact lattice256entry232
  · exact lattice256entry233
  · exact lattice256entry234
  · exact lattice256entry235
  · exact lattice256entry236
  · exact lattice256entry237
  · exact lattice256entry238
  · exact lattice256entry239
  · exact lattice256entry240
  · exact lattice256entry241
  · exact lattice256entry242
  · exact lattice256entry243
  · exact lattice256entry244
  · exact lattice256entry245
  · exact lattice256entry246
  · exact lattice256entry247
  · exact lattice256entry248
  · exact lattice256entry249
  · exact lattice256entry250
  · exact lattice256entry251
  · exact lattice256entry252
  · exact lattice256entry253
  · exact lattice256entry254
  · exact lattice256entry255

theorem lattice256Literal_valid : lattice256Literal.Valid := by
  refine ⟨pos256 ▸ lattice256Table_valid.1,neg256 ▸ lattice256Table_valid.2.1,?_⟩
  intro r
  rw [residue256]
  exact lattice256Table_valid.2.2 r

#print axioms lattice256Literal_valid

end MathProofs.SequentialRobustLearning
