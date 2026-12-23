import MathProofs.SequentialMiddleCurvatureReplayW48
import MathProofs.SequentialMiddleObsCacheN5W40Certified



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P200
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2263 1000).hull (ratio 2353 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨10,by decide⟩,⟨0,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨323631321799826183698148434319394649275,323631321799826183698148434319394649276⟩,⟨732377681233006653708909906864790091308,761504500194991010241743265953535609747⟩,⟨715548852499415692156606188280181569546,715872483821215518340304336714500964199⟩,⟨647234253973026048201202190973080590457,647526987692597747001835932352987004122⟩⟩
def K : DyadicBox := ⟨6760127674597254292201572955913560927673,6776921976099372253831853040099789436400⟩
def mask : ℕ := 1267650600228229357516232851455
def R : DyadicBox := ⟨-214441045869116596634330936146683255,-190460381049146261144608257544409203⟩
def obs : Array DyadicBox := #[⟨-6061426785659736998670700951355931761,-5055436967180322108648769888341822501⟩,⟨-16633701152471576220423148984309299309,-14902173722772685333619503652180070435⟩,⟨-5800366547856297069525944910047345281,-5332496172136806337802559192120484056⟩,⟨-1906468743757232289794253313648709269,-1697584289527411238127185707235065623⟩,⟨-482478010717932047072884302365593891,-442982968199964604224912777610157951⟩]
def chunk (j : Fin 5) : DyadicBox := obs[j.val]?.getD (integer 0)
theorem aff : fixedAffineDataW43 A B (middleCurvTimeBoxW48 p) = T := by decide +kernel
theorem coeff : middleCurvCoeffW48 B W p = some K := by decide +kernel

theorem chunk00 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 0 =
      some (chunk 0) := by decide +kernel

theorem chunk01 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 1 =
      some (chunk 1) := by decide +kernel

theorem chunk02 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 2 =
      some (chunk 2) := by decide +kernel

theorem chunk03 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 3 =
      some (chunk 3) := by decide +kernel

theorem chunk04 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 4 =
      some (chunk 4) := by decide +kernel

theorem chunks (j : Fin 5) :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) j =
      some (chunk j) := by
  fin_cases j
  · exact chunk00
  · exact chunk01
  · exact chunk02
  · exact chunk03
  · exact chunk04

theorem cert :
    middleCurvHybridRowW48 B W K (fixedAffineDataW43 A B (middleCurvTimeBoxW48 p))
      MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) p = some R := by
  rw [aff,middleCurvHybridRow_from_chunks_w48 _ _ _ _ _ _ _ _ chunks]
  decide +kernel
#print axioms cert
end MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P200



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P201
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2263 1000).hull (ratio 2353 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨10,by decide⟩,⟨0,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨325998651412874519277384907141253754412,325998651412874519277384907141253754413⟩,⟨737734948147335037124722044860657246233,767074826774493743859686686503370084134⟩,⟨720783018273865562122298029689312051004,721109016925278436641575414596453304762⟩,⟨661541758048411094610774224735689334634,661840962823647825092280680739640347462⟩⟩
def K : DyadicBox := ⟨6983185097905978085312037071131207970841,7000739167171699560807027555098074945914⟩
def mask : ℕ := 1267650600228229366312325873663
def R : DyadicBox := ⟨-218392309210596479389513944341311620,-193804052672036352441078175400043413⟩
def obs : Array DyadicBox := #[⟨-6130857896881383008796070910815588989,-5091473742420505535572240479297139845⟩,⟨-17096871348696864684903243361257318041,-15274901763566850978118849790582595319⟩,⟨-5847748306207972115363839814855395187,-5425940837920899299512791292742465389⟩,⟨-1884469725737066660157406512765655884,-1675047857817562202615077534559697147⟩,⟨-493566735369502414012389727742841460,-444875512709767442886931758229967755⟩]
def chunk (j : Fin 5) : DyadicBox := obs[j.val]?.getD (integer 0)
theorem aff : fixedAffineDataW43 A B (middleCurvTimeBoxW48 p) = T := by decide +kernel
theorem coeff : middleCurvCoeffW48 B W p = some K := by decide +kernel

theorem chunk00 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 0 =
      some (chunk 0) := by decide +kernel

theorem chunk01 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 1 =
      some (chunk 1) := by decide +kernel

theorem chunk02 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 2 =
      some (chunk 2) := by decide +kernel

theorem chunk03 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 3 =
      some (chunk 3) := by decide +kernel

theorem chunk04 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 4 =
      some (chunk 4) := by decide +kernel

theorem chunks (j : Fin 5) :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) j =
      some (chunk j) := by
  fin_cases j
  · exact chunk00
  · exact chunk01
  · exact chunk02
  · exact chunk03
  · exact chunk04

theorem cert :
    middleCurvHybridRowW48 B W K (fixedAffineDataW43 A B (middleCurvTimeBoxW48 p))
      MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) p = some R := by
  rw [aff,middleCurvHybridRow_from_chunks_w48 _ _ _ _ _ _ _ _ chunks]
  decide +kernel
#print axioms cert
end MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P201



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P202
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2263 1000).hull (ratio 2353 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨10,by decide⟩,⟨1,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨321291736216460372394558962700124215552,321291736216460372394558962700124215553⟩,⟨727083199057849822728886932590381099793,755999455317331256244397239233392279197⟩,⟨710376028774593883364369866529974640585,710697320510810343736764425492674764804⟩,⟨633298586755386960198135392290374916142,633585017595167777457383757461017329052⟩⟩
def K : DyadicBox := ⟨6548207423115180878127002359579961629419,6564286079063131851954730530630382656683⟩
def mask : ℕ := 1267650600228229357516232851455
def R : DyadicBox := ⟨-205452390014974855700703296520463481,-182999169261331830334219946390181479⟩
def obs : Array DyadicBox := #[⟨-5988751620423141133360167916724809337,-5015358722659272707591004666785639677⟩,⟨-16186181873339357983550607075911391655,-14540475706669877891479157154239223268⟩,⟨-5723995625555599955674578251651843898,-5276428838355284626713663022928362089⟩,⟨-1926522284922335242673214696050825703,-1718669944702438368042453448159887274⟩,⟨-474622940383317884731066718899769918,-437744958836097318494114149346075610⟩]
def chunk (j : Fin 5) : DyadicBox := obs[j.val]?.getD (integer 0)
theorem aff : fixedAffineDataW43 A B (middleCurvTimeBoxW48 p) = T := by decide +kernel
theorem coeff : middleCurvCoeffW48 B W p = some K := by decide +kernel

theorem chunk00 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 0 =
      some (chunk 0) := by decide +kernel

theorem chunk01 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 1 =
      some (chunk 1) := by decide +kernel

theorem chunk02 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 2 =
      some (chunk 2) := by decide +kernel

theorem chunk03 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 3 =
      some (chunk 3) := by decide +kernel

theorem chunk04 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 4 =
      some (chunk 4) := by decide +kernel

theorem chunks (j : Fin 5) :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) j =
      some (chunk j) := by
  fin_cases j
  · exact chunk00
  · exact chunk01
  · exact chunk02
  · exact chunk03
  · exact chunk04

theorem cert :
    middleCurvHybridRowW48 B W K (fixedAffineDataW43 A B (middleCurvTimeBoxW48 p))
      MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) p = some R := by
  rw [aff,middleCurvHybridRow_from_chunks_w48 _ _ _ _ _ _ _ _ chunks]
  decide +kernel
#print axioms cert
end MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P202



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P203
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2263 1000).hull (ratio 2353 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨10,by decide⟩,⟨1,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨328338236996240330580974378760524188136,328338236996240330580974378760524188137⟩,⟨743029430322491868104745019135066237750,772579871652153497857032713223513414687⟩,⟨725955841998687370914534351439518979968,726284180235683611245115325818279504160⟩,⟨675887225754979458546535679600515927099,676192918756225491770663465977540131511⟩⟩
def K : DyadicBox := ⟨7212535011740447631597820964243619802817,7230877025881908548658505081559857707225⟩
def mask : ℕ := 1267650600228229225574837518335
def R : DyadicBox := ⟨-217506252321998343006394432627213843,-192178955447950307241285534429493714⟩
def obs : Array DyadicBox := #[⟨-6195229417591856073349183760655207910,-5122497540487908066793317636474358148⟩,⟨-17564707617249625482924863104616371196,-15649749419261851610197660446994273423⟩,⟨-5961275031489214427317606863519188580,-5465690018761204884753941024319364576⟩,⟨-1861151679740917225805689633332303786,-1651707449888927936164316584443861542⟩,⟨-495411622210461123231798681867319247,-452866637646139698023537528424682497⟩]
def chunk (j : Fin 5) : DyadicBox := obs[j.val]?.getD (integer 0)
theorem aff : fixedAffineDataW43 A B (middleCurvTimeBoxW48 p) = T := by decide +kernel
theorem coeff : middleCurvCoeffW48 B W p = some K := by decide +kernel

theorem chunk00 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 0 =
      some (chunk 0) := by decide +kernel

theorem chunk01 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 1 =
      some (chunk 1) := by decide +kernel

theorem chunk02 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 2 =
      some (chunk 2) := by decide +kernel

theorem chunk03 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 3 =
      some (chunk 3) := by decide +kernel

theorem chunk04 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 4 =
      some (chunk 4) := by decide +kernel

theorem chunks (j : Fin 5) :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) j =
      some (chunk j) := by
  fin_cases j
  · exact chunk00
  · exact chunk01
  · exact chunk02
  · exact chunk03
  · exact chunk04

theorem cert :
    middleCurvHybridRowW48 B W K (fixedAffineDataW43 A B (middleCurvTimeBoxW48 p))
      MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) p = some R := by
  rw [aff,middleCurvHybridRow_from_chunks_w48 _ _ _ _ _ _ _ _ chunks]
  decide +kernel
#print axioms cert
end MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P203
