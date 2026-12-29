import MathProofs.CorrelationGapBlockMinimumThreeGlobalEndpoint6Part00
import MathProofs.CorrelationGapBlockMinimumThreeGlobalEndpoint6Part01
import MathProofs.CorrelationGapBlockMinimumThreeGlobalEndpoint6Part02
import MathProofs.CorrelationGapBlockMinimumThreeGlobalEndpoint6Part03
import MathProofs.CorrelationGapBlockMinimumThreeGlobalEndpoint6Part04
import MathProofs.CorrelationGapBlockMinimumThreeGlobalEndpoint6Part05
import MathProofs.CorrelationGapBlockMinimumThreeGlobalEndpoint6Part06
import MathProofs.CorrelationGapBlockMinimumThreeGlobalEndpoint6Part07

namespace MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.EP6

open MathProofs.CorrelationGapBlock

open Finset hiding expect

noncomputable section

set_option maxHeartbeats 0

set_option maxRecDepth 100000

theorem cover (i:Fin 151):active0 i → active1 i → covered i:=by
  fin_cases i
  · exact c000
  · exact c001
  · exact c002
  · exact c003
  · exact c004
  · exact c005
  · exact c006
  · exact c007
  · exact c008
  · exact c009
  · exact c010
  · exact c011
  · exact c012
  · exact c013
  · exact c014
  · exact c015
  · exact c016
  · exact c017
  · exact c018
  · exact c019
  · exact c020
  · exact c021
  · exact c022
  · exact c023
  · exact c024
  · exact c025
  · exact c026
  · exact c027
  · exact c028
  · exact c029
  · exact c030
  · exact c031
  · exact c032
  · exact c033
  · exact c034
  · exact c035
  · exact c036
  · exact c037
  · exact c038
  · exact c039
  · exact c040
  · exact c041
  · exact c042
  · exact c043
  · exact c044
  · exact c045
  · exact c046
  · exact c047
  · exact c048
  · exact c049
  · exact c050
  · exact c051
  · exact c052
  · exact c053
  · exact c054
  · exact c055
  · exact c056
  · exact c057
  · exact c058
  · exact c059
  · exact c060
  · exact c061
  · exact c062
  · exact c063
  · exact c064
  · exact c065
  · exact c066
  · exact c067
  · exact c068
  · exact c069
  · exact c070
  · exact c071
  · exact c072
  · exact c073
  · exact c074
  · exact c075
  · exact c076
  · exact c077
  · exact c078
  · exact c079
  · exact c080
  · exact c081
  · exact c082
  · exact c083
  · exact c084
  · exact c085
  · exact c086
  · exact c087
  · exact c088
  · exact c089
  · exact c090
  · exact c091
  · exact c092
  · exact c093
  · exact c094
  · exact c095
  · exact c096
  · exact c097
  · exact c098
  · exact c099
  · exact c100
  · exact c101
  · exact c102
  · exact c103
  · exact c104
  · exact c105
  · exact c106
  · exact c107
  · exact c108
  · exact c109
  · exact c110
  · exact c111
  · exact c112
  · exact c113
  · exact c114
  · exact c115
  · exact c116
  · exact c117
  · exact c118
  · exact c119
  · exact c120
  · exact c121
  · exact c122
  · exact c123
  · exact c124
  · exact c125
  · exact c126
  · exact c127
  · exact c128
  · exact c129
  · exact c130
  · exact c131
  · exact c132
  · exact c133
  · exact c134
  · exact c135
  · exact c136
  · exact c137
  · exact c138
  · exact c139
  · exact c140
  · exact c141
  · exact c142
  · exact c143
  · exact c144
  · exact c145
  · exact c146
  · exact c147
  · exact c148
  · exact c149
  · exact c150

theorem w0:∃i:Fin 151,active0 i∧active1 i∧∀a b c:Fin 4,a ≤ b → b ≤ c → (a.val,b.val,c.val)∈S 0 → faceTight K D i (a.val,b.val,c.val):=by
  refine ⟨0,?_,?_,?_⟩

  · change (0:ℚ)*(87/59:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(-1:ℚ)+(2:ℚ)
    decide +kernel

  · change (0:ℚ)*(87/59:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(-1:ℚ)+(2:ℚ)
    decide +kernel

  · change ∀a b c:Fin 4,a ≤ b → b ≤ c → (a.val,b.val,c.val)∈({(0,0,1),(0,0,2),(0,0,3),(0,1,2),(0,1,3),(0,2,3),(1,1,2),(1,1,3),(1,2,2),(1,2,3),(1,3,3),(2,2,2),(2,2,3),(2,3,3),(3,3,3)}:Finset Triple) → rewardQ roots ![(-1:ℚ),(-1:ℚ),(-1:ℚ),(-1:ℚ),(-1:ℚ)] (a.val,b.val,c.val)=(0:ℚ)*(a.val:ℚ)*b.val*c.val+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*featureQ (a.val,b.val,c.val) i)
    decide +kernel

theorem witness (f:Fin 1):∃i:Fin 151,active0 i∧active1 i∧∀a b c:Fin 4,a ≤ b → b ≤ c → (a.val,b.val,c.val)∈S f → faceTight K D i (a.val,b.val,c.val):=by
  fin_cases f
  · exact w0

theorem supported_classification (p:SortedGrid 3 → ℝ)(pn:∀x,0 ≤ p x)(mom:GridMoments p)
    (G:(∑x,p x*gridProd x)=((87/59:ℚ):ℝ)):
    (∀t:ℝ,0 ≤ t → t ≤ 1/6 → ((1:ℚ):ℝ) ≤ tvDistance p (massN pt (weight t))) ↔ ∃f:Fin 1,supportedOn p (S f):=by
  have H:=endpoint_face_table K D (87/59:ℚ) (2:ℚ) S5.all_cert S5.dual_endpoint1 p pn mom G
  have E:((2:ℚ):ℝ)/2=((1:ℚ):ℝ):=by norm_num
  rw [E] at H
  exact H.trans (maximal_support_iff K D (87/59:ℚ) (87/59:ℚ) (2:ℚ) (2:ℚ) S p cover witness)

theorem gap0 (p:SortedGrid 3 → ℝ)(pn:∀x,0 ≤ p x)(mom:GridMoments p)(hp:supportedOn p (S 0)):
    ((7/15:ℚ):ℝ) ≤ (∑x,p x*gridProd x)-1/3∧(∑x,p x*gridProd x)-1/3 ≤ ((202/177:ℚ):ℝ):=by
  have L:=supported_product_bound p pn mom (S 0) hp (-1) ![(-2/5:ℚ),(0:ℚ),(2/5:ℚ),(-4/5:ℚ)] (-4/5:ℚ)
    (by change ∀u v w:Fin 4,u ≤ v → v ≤ w → (u.val,v.val,w.val)∈({(0,0,1),(0,0,2),(0,0,3),(0,1,2),(0,1,3),(0,2,3),(1,1,2),(1,1,3),(1,2,2),(1,2,3),(1,3,3),(2,2,2),(2,2,3),(2,3,3),(3,3,3)}:Finset Triple) → (-1:ℚ)*(u.val:ℚ)*v.val*w.val ≤ ∑i,![(-2/5:ℚ),(0:ℚ),(2/5:ℚ),(-4/5:ℚ)] i*featureQ (u.val,v.val,w.val) i;decide +kernel) (by decide +kernel)
  have U:=supported_product_bound p pn mom (S 0) hp 1 ![(81/59:ℚ),(-243/118:ℚ),(81/118:ℚ),(56/59:ℚ)] (87/59:ℚ)
    (by change ∀u v w:Fin 4,u ≤ v → v ≤ w → (u.val,v.val,w.val)∈({(0,0,1),(0,0,2),(0,0,3),(0,1,2),(0,1,3),(0,2,3),(1,1,2),(1,1,3),(1,2,2),(1,2,3),(1,3,3),(2,2,2),(2,2,3),(2,3,3),(3,3,3)}:Finset Triple) → (1:ℚ)*(u.val:ℚ)*v.val*w.val ≤ ∑i,![(81/59:ℚ),(-243/118:ℚ),(81/118:ℚ),(56/59:ℚ)] i*featureQ (u.val,v.val,w.val) i;decide +kernel) (by decide +kernel)
  push_cast at L U ⊢
  constructor <;> linarith only [L,U]

theorem feasible_supports (p:SortedGrid 3 → ℝ)(pn:∀x,0 ≤ p x)(mom:GridMoments p)
    (G:(∑x,p x*gridProd x)=((87/59:ℚ):ℝ)):
    (∀t:ℝ,0 ≤ t → t ≤ 1/6 → ((1:ℚ):ℝ) ≤ tvDistance p (massN pt (weight t))) ↔ (supportedOn p (S 0)):=by
  rw [supported_classification p pn mom G]
  constructor
  · rintro ⟨i,H⟩
    fin_cases i

    · exact H

  · exact fun H=> ⟨0,H⟩

#print axioms feasible_supports
end
end MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.EP6
