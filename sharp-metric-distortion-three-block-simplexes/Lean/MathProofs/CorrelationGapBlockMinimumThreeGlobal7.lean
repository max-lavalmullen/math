import MathProofs.CorrelationGapBlockMinimumThreeGlobal7Shard00
import MathProofs.CorrelationGapBlockMinimumThreeGlobal7Shard01
import MathProofs.CorrelationGapBlockMinimumThreeGlobal7Shard02
import MathProofs.CorrelationGapBlockMinimumThreeGlobal7Shard03
import MathProofs.CorrelationGapBlockMinimumThreeGlobal7Shard04
import MathProofs.CorrelationGapBlockMinimumThreeGlobal7Shard05
import MathProofs.CorrelationGapBlockMinimumThreeGlobal7Shard06
import MathProofs.CorrelationGapBlockMinimumThreeGlobal7Shard07
import MathProofs.CorrelationGapBlockMinimumThreeGlobal7Shard08
import MathProofs.CorrelationGapBlockMinimumThreeGlobal7Shard09
namespace MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.S7
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open Finset hiding expect
open Matrix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000


theorem all_cert (i:Fin 151):rationalCert 3 roots (maskData i) (newK i) (newDual i):=by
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

theorem dual_endpoint0 (i:Fin 151):newK i*(47/27)+∑j,newDual i j*(![1,3,5,3]:Fin 4→ℚ) j≤endData i+(38/27):=by
  revert i
  decide +kernel

theorem dual_endpoint1 (i:Fin 151):newK i*(137/78)+∑j,newDual i j*(![1,3,5,3]:Fin 4→ℚ) j≤endData i+(4/3):=by
  revert i
  decide +kernel

theorem bound (p:SortedGrid 3→ℝ)(pn:∀x,0≤ p x)(mom:GridMoments p)
    (lo:(47/27:ℝ)≤ ∑x,p x*gridProd x)(hi:(∑x,p x*gridProd x)≤(137/78:ℝ)):
    ∃t:ℝ,0≤ t∧t≤1/6∧tvDistance p (massN pt (weight t))≤(-26/11:ℝ)*((∑x,p x*gridProd x)-1/3)+(133/33:ℝ):=by
  let C:ℝ:=2*(((-26/11:ℝ)*((∑x,p x*gridProd x)-1/3))+(133/33:ℝ))
  have cert (i:Fin 151):(∑x,p x*rewardR pt (fun j=>(maskData i j:ℝ)) x)≤C+(endData i:ℝ):=by
    have B:=affine_moment_bound p pn mom (rewardR pt (fun j=>(maskData i j:ℝ))) (newK i:ℝ) (fun j=>(newDual i j:ℝ))
      (rationalCert_bound pt FiniteMinimum3.point_inj roots (by intro j;simp [pt,FiniteMinimum3.point,roots,toTriple_tripleToGrid]) (maskData i) (newK i) (newDual i) (all_cert i))
    have J:(∑j,(newDual i j:ℝ)*momentVector 3 j)=((∑j,newDual i j*(![1,3,5,3]:Fin 4→ℚ) j:ℚ):ℝ):=by
      push_cast
      apply sum_congr rfl
      intro j _
      fin_cases j <;> norm_num [momentVector]
    have D0:((newK i*(47/27)+∑j,newDual i j*(![1,3,5,3]:Fin 4→ℚ) j:ℚ):ℝ)≤(endData i:ℝ)+(38/27:ℝ):=by
      have H:= (Rat.cast_le (K:=ℝ)).2 (dual_endpoint0 i)
      push_cast at H
      push_cast
      exact H
    have D1:((newK i*(137/78)+∑j,newDual i j*(![1,3,5,3]:Fin 4→ℚ) j:ℚ):ℝ)≤(endData i:ℝ)+(4/3:ℝ):=by
      have H:= (Rat.cast_le (K:=ℝ)).2 (dual_endpoint1 i)
      push_cast at H
      push_cast
      exact H
    have D0':(newK i:ℝ)*(47/27)+∑j,(newDual i j:ℝ)*momentVector 3 j≤(endData i:ℝ)+(38/27:ℝ):=by
      rw [J]
      push_cast at D0 ⊢
      exact D0
    have D1':(newK i:ℝ)*(137/78)+∑j,(newDual i j:ℝ)*momentVector 3 j≤(endData i:ℝ)+(4/3:ℝ):=by
      rw [J]
      push_cast at D1 ⊢
      exact D1
    have H:=affine_interval_le (newK i:ℝ) (∑j,(newDual i j:ℝ)*momentVector 3 j) (47/27) (137/78) ((endData i:ℝ)+(38/27)) ((endData i:ℝ)+(4/3)) (∑x,p x*gridProd x) (by norm_num) D0' D1' lo hi
    dsimp [C]
    norm_num at H ⊢
    linarith only [B,H]
  obtain ⟨t,t0,t1,T⟩:=Global.segment_bound p pn mom C cert
  exact ⟨t,t0,t1,by dsimp [C] at T;linarith⟩
#print axioms bound
end
end MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.S7
