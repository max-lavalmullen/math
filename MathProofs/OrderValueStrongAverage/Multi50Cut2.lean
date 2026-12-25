import MathProofs.OrderValueStrongAverage.Multi50Cut2Flow
import MathProofs.OrderValueStrongAverage.Multi50Cut2X
import MathProofs.OrderValueStrongAverage.Multi50Cut2Rank
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
namespace Multi50Cut2
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem flow_check:∀ k∈fastGrid sizes,0<∑ i,k i→β k=fastChoiceWeight 50 sizes choice k+∑ j,fastIncoming sizes β j k:=
  compactFlow_valid 50 sizes ext entries choice inside_flow outside_flow
theorem cut_bound {F:ℝ→ℝ}{c:Fin 50→NNReal}{B:ℝ}
    (M:Recurrences F c B univ)(hF:StageShape F)(muB:F 0≤B)
    (act:∀ i:Fin 50,B≤F (c i))(sort:Antitone c):
    (∑ r∈range 50,subsetAvg univ (r+1) (subsetG M))≤
      (∑ i:Fin 50,(p (rankBlock i):ℝ)*deficit F B (c i))+
      (∑ i:Fin 50,(q i:ℝ)*surplus F B (c i)):=
  multiFast_bound M hF muB act sort A sizes sz dj cover ane order choice β flow_check rankBlock rm p q xp yq
#print axioms cut_bound

end
end Multi50Cut2
end StrongAverage
end HeterogeneousSure
end OrderValue
