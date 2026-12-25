import MathProofs.OrderValueStrongAverage.MultiData
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
namespace Multi50Cut0
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def sizes:Fin 2→ℕ:=![14, 36]
def lo:Fin 2→ℕ:=![0, 14]
def hi:Fin 2→ℕ:=![14, 50]
def A:Fin 2→Finset (Fin 50):=blockInterval lo hi
def rankBlock:Fin 50→Fin 2:=![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
def ext:Fin 2→ℕ:=![8, 10]
def rangeExt:Fin 2→ℕ:=![15, 37]
def thresholds:List ℕ:=[10, 8, 7, 5, 4, 3, 2, 1, 0, 0, 0, 0, 0, 0, 0]
def entries:List ℚ:=[(62162137/8134525:ℚ), (9065146/1626905:ℚ), (5726344/1626905:ℚ), (14117157/6507620:ℚ), (10547429/8134525:ℚ), (865436/1162075:ℚ), (143344/353675:ℚ), (333064/1626905:ℚ), (30566/325381:ℚ), (61132/1626905:ℚ), (2405201/1162075:ℚ), (21674304/8134525:ℚ), (2332047/929660:ℚ), (2363272/1162075:ℚ), (1376439/929660:ℚ), (9792/10105:ℚ), (14756/27025:ℚ), (50592/232415:ℚ), (0:ℚ), (0:ℚ), (3721588/8134525:ℚ), (28343523/32538100:ℚ), (1239342/1162075:ℚ), (482443/464830:ℚ), (395811/464830:ℚ), (686868/1162075:ℚ), (383656/1162075:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (13/140:ℚ), (1872/8225:ℚ), (351/1081:ℚ), (1768/5405:ℚ), (4641/21620:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (143/8225:ℚ), (3861/75670:ℚ), (429/5405:ℚ), (1547/21620:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (429/151340:ℚ), (1716/189175:ℚ), (273/21620:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (143/378350:ℚ), (117/108100:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (13/378350:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ)]
def choice:(Fin 2→ℕ)→Bool:=mixedChoice rangeExt thresholds 1
def β:(Fin 2→ℕ)→ℚ:=mixedBeta ext entries
def p:Fin 2→ℚ:=![(13863849/16269050:ℚ), (24751717/29284290:ℚ)]
def q:Fin 50→ℚ:=![(15961614/8134525:ℚ), (15036384/8134525:ℚ), (16186797/9296600:ℚ), (106718697/65076200:ℚ), (70351257/45553340:ℚ), (7200513/4951450:ℚ), (41163609667/30065204400:ℚ), (5535584311/4295029200:ℚ), (1302477763/1073757300:ℚ), (408527629/357919100:ℚ), (384311707/357919100:ℚ), (45999433/45553340:ℚ), (108112469/113883350:ℚ), (203195407/227766700:ℚ), (119249483/130152400:ℚ), (3887277227/4555334000:ℚ), (1359517543/1708250250:ℚ), (2793246557/3758150550:ℚ), (88926463/127937040:ℚ), (593040043/911066800:ℚ), (11470325087/18790752750:ℚ), (9232564039/16106359500:ℚ), (48617684707/90195613200:ℚ), (5086501753/10021734800:ℚ), (6255397/13071828:ℚ), (514500393/1138833500:ℚ), (5836159279/13666002000:ℚ), (22545613/55779600:ℚ), (411264611/1073757300:ℚ), (29687512/81698925:ℚ), (615225031/1782522000:ℚ), (148006564697/450978066000:ℚ), (39135878/125271685:ℚ), (559394797/1879075275:ℚ), (8537513917/30065204400:ℚ), (5822681273/21475146000:ℚ), (73776718/284708375:ℚ), (169379807/683300100:ℚ), (648691531/2733200400:ℚ), (20513577209/90195613200:ℚ), (24592392887/112744516500:ℚ), (238431187/1138833500:ℚ), (287926501/1431676400:ℚ), (33214073/171801168:ℚ), (199699033/1073757300:ℚ), (68658763/383484750:ℚ), (8642375963/50108674000:ℚ), (2822429/16976400:ℚ), (164366399/1024950150:ℚ), (4532573/29284290:ℚ)]

theorem sz:∀ j,(A j).card=sizes j:=by decide +kernel
theorem dj:Pairwise (fun i j=>Disjoint (A i) (A j)):=by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | contradiction | decide +kernel
theorem cover:blockUnion A=univ:=by decide +kernel
theorem ane:∀ i,(A i).Nonempty:=by decide +kernel
theorem order:∀ a b,a<b→∀ i∈A a,∀ j∈A b,i≤j:=by
  intro a b hab i hi' j hj'
  have I:lo a ≤ i.val ∧ i.val < hi a:=(blockInterval_mem lo hi a i).mp hi'
  have J:lo b ≤ j.val ∧ j.val < hi b:=(blockInterval_mem lo hi b j).mp hj'
  have H:∀ a b:Fin 2,a<b→hi a≤lo b:=by decide +kernel
  exact le_of_lt (I.2.trans_le ((H a b hab).trans J.1))
theorem rm:∀ i,i∈A (rankBlock i):=by decide +kernel

theorem flow_check:∀ k∈fastGrid sizes,0<∑ i,k i→β k=fastChoiceWeight 50 sizes choice k+∑ j,fastIncoming sizes β j k:=by
  decide +kernel

theorem xp:∀ j,p j=fastX 50 sizes choice j:=by
  intro j
  fin_cases j <;> decide +kernel

theorem yq:∀ i,q i=fastY A sizes β i:=by
  intro i
  fin_cases i <;> decide +kernel

theorem cut_bound {F:ℝ→ℝ}{c:Fin 50→NNReal}{B:ℝ}
    (M:Recurrences F c B univ)(hF:StageShape F)(muB:F 0≤B)
    (act:∀ i:Fin 50,B≤F (c i))(sort:Antitone c):
    (∑ r∈range 50,subsetAvg univ (r+1) (subsetG M))≤
      (∑ i:Fin 50,(p (rankBlock i):ℝ)*deficit F B (c i))+
      (∑ i:Fin 50,(q i:ℝ)*surplus F B (c i)):=
  multiFast_bound M hF muB act sort A sizes sz dj cover ane order choice β flow_check rankBlock rm p q xp yq
#print axioms cut_bound
end
end Multi50Cut0
end StrongAverage
end HeterogeneousSure
end OrderValue
