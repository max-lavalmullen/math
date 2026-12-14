import MathProofs.SequentialMiddleCurvatureReplayW48
import MathProofs.SequentialMiddleObsCacheN5W40Certified



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P124
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1974 1000).hull (ratio 2070 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨6,by decide⟩,⟨2,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨195295689889606856595774936587575093637,195295689889606856595774936587575093638⟩,⟨385513691842083934920059724823873234839,404262078071486193153254118736280443831⟩,⟨431798770345920759933258384795128532031,431994066035810366789854159731716107128⟩,⟨142228892587714699458060220939997939698,142293220445058758571338402858107391510⟩⟩
def K : DyadicBox := ⟨1657393745821409827306336381096193535385,1659399262968583325562991349449099222911⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-55267853262867563569515849153140440,-52845326783832920999045965397169292⟩
def obs : Array DyadicBox := #[⟨-1206162502358630488479514827507903560,-1081248679377728663227140647504465731⟩,⟨-3857182669079431951860844752399951563,-3694265231370595348514544101955712711⟩,⟨-2746473254763756970300148373936835513,-2682573881707802993739148723225722674⟩,⟨-688983286654969028040787203200325121,-667837301350507390241502856753591640⟩,⟨-58031951453781413745508150006030298,-55841421977387918261844135661997904⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P124



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P125
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1974 1000).hull (ratio 2070 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨6,by decide⟩,⟨2,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨206856198289684054770031417649969156264,206856198289684054770031417649969156265⟩,⟨408334135423836324116042018441039114465,428192330459645993373965034535436153469⟩,⟨457359054418491445096539464424081804499,457565910616781129151309495841731773659⟩,⟨169011193575275102745011393934293181760,169087634639759623370404886197492771628⟩⟩
def K : DyadicBox := ⟨1828295265754666882671899735878388105063,1830670123149911850114515555200440034201⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-65732630840571996101337071914576386,-62682059441945571951594448314508075⟩
def obs : Array DyadicBox := #[⟨-1470296828048861430699348959227155869,-1314963298521417107736143734199677343⟩,⟨-4513183543118737824790881881085138988,-4320191234378374059440856523966934370⟩,⟨-3261425586030020806483586421159805958,-3169419241533286208834997592042025214⟩,⟨-858822210293479071300142346220640629,-829844222124846357931910101478188514⟩,⟨-73312466692605648229835883508933675,-70318567572686260709272348666907568⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P125



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P126
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1974 1000).hull (ratio 2070 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨6,by decide⟩,⟨3,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨193174169880298586029422523333408023701,193174169880298586029422523333408023702⟩,⟨381325811343709408822080061060147438785,399870531652218073080904623300154609064⟩,⟨427108089605340173711053199090165140402,427301263775220472297082621613498548430⟩,⟨137643914933252720267791308175109450016,137706169078405706572751865076138445705⟩⟩
def K : DyadicBox := ⟨1628809513452043060034059374651278828941,1630754773716087679576161387877013498685⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-49543131388103475744482955220236539,-47331429795174073540446781861335833⟩
def obs : Array DyadicBox := #[⟨-1162100696905619750827690361381370679,-1042348567927784003675547888620637883⟩,⟨-3738756926599020383470997981262946679,-3581677860803544989965295669431543546⟩,⟨-2653875122482352820019349118878076321,-2594310503704414720197354848780242494⟩,⟨-666416954739572591052831712019430556,-635388017118491708644564576113081920⟩,⟨-55561968358895244704348407723980368,-53498238083940152945027870281909577⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P126



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P127
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1974 1000).hull (ratio 2070 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨6,by decide⟩,⟨3,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨208977718298992325336383830904136226201,208977718298992325336383830904136226202⟩,⟨412522015922210850214021682204764910520,432583876878914113446314529971561988239⟩,⟨462049735159072031318744650129045196130,462258712877371023644081033959949332360⟩,⟨174264852008418636930478065665840214648,174343669218734520529270683515530780105⟩⟩
def K : DyadicBox := ⟨1862661508487493076000488572895451277531,1865112430871442332833086436050487781743⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-62760442768728701922804209485464555,-59819806877149637083487912665624528⟩
def obs : Array DyadicBox := #[⟨-1523668468819742121715292615012949406,-1362312309098445160090921019812942372⟩,⟨-4635092171567913139821444413133952479,-4437122297687269619712400306825785806⟩,⟨-3356741265803655659306043494358141222,-3258733593988202248571546795155648863⟩,⟨-892820636702597549627525453919309251,-862052792702542871937088483898479257⟩,⟨-76482806847061146192856449390096739,-73319579161455685434977755048823993⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P127
