import MathProofs.SequentialMiddleCurvatureReplayW48
import MathProofs.SequentialMiddleObsCacheN5W40Certified



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2165B2263W48.P120
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2165 1000).hull (ratio 2263 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨6,by decide⟩,⟨0,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨199892279283121287893284940707842572382,199892279283121287893284940707842572383⟩,⟨432766784647957588288961896632479169206,452356228017703474502503820821847741303⟩,⟨441961829494981167532053003905039927536,442161721774264288819946288845747770112⟩,⟨152509856644693002138329178282327606300,152578834417938001234728241682726668995⟩⟩
def K : DyadicBox := ⟨1722180589764901948517635972064217475051,1724324323478045813513630675081500207961⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-62654519603497574520179187761264842,-59857481515291482811039323039659317⟩
def obs : Array DyadicBox := #[⟨-1319167005627623200716342458864563227,-1182456413881707870319509241524633768⟩,⟨-4024082634580617603372347955003561255,-3860673635574295494238861800008056007⟩,⟨-2853114538907735441174304776697446494,-2776462448465952629382662595487006266⟩,⟨-759169004682840961062612843372562327,-735539074689699788117705611344913015⟩,⟨-68158252236685561486557030174692756,-65722066525289810663285136553274127⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2165B2263W48.P120



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2165B2263W48.P121
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2165 1000).hull (ratio 2263 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨6,by decide⟩,⟨0,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨202259608896169623472521413529701677519,202259608896169623472521413529701677520⟩,⟨437892053260207234818008860291804131828,457713494932031857918315958817714896228⟩,⟨447195995269431037497744845314170408994,447398254878327207121217366727700110675⟩,⟨157992816769765871085081909173344464382,158064274398336547643691172813857057997⟩⟩
def K : DyadicBox := ⟨1757140258613196024088210988376926204860,1759359498883783118048194440170763941669⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-64868612292650460534189132190287916,-61942435901052236022977148064751837⟩
def obs : Array DyadicBox := #[⟨-1374877843967038577879498253105217587,-1231866916990544027075051252673519937⟩,⟨-4154206917657536211711177847417308523,-3985909154548032713049594349421535478⟩,⟨-2948694465822639731241166183698296395,-2866565394063788398728809332253863170⟩,⟨-793226133481216542120334813213112950,-767816809415483616343790223802503229⟩,⟨-71566330899223793762389600161771862,-68976734950383432904332307457540830⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2165B2263W48.P121



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2165B2263W48.P122
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2165 1000).hull (ratio 2263 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨6,by decide⟩,⟨1,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨197552693699755476589695469088572138659,197552693699755476589695469088572138660⟩,⟨427701581859970606816690690576758680196,447061745842546643522480846547438749788⟩,⟨436789005770159358739816682154832998574,436986558463859114216406377623921570717⟩,⟨147217256487461178721848837209122112736,147283840502154738730316430532147495879⟩⟩
def K : DyadicBox := ⟨1688706563177064973768509161965451999084,1690778601951473011121248194500029324599⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-59074714774954803566472257072602304,-56465667953394984568441270706982956⟩
def obs : Array DyadicBox := #[⟨-1265904935966812213141240247110972879,-1135240497642035304625411756944293632⟩,⟨-3896387018262748271540879944604267431,-3738019051478666950391806775151353493⟩,⟨-2758685097410903127182881367044550311,-2687202195771656757591139151603642409⟩,⟨-726417002527303841956972245573498976,-704441607804441106715336170037786095⟩,⟨-64932190555440352504755697891285011,-62641227251883689146055294761251540⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2165B2263W48.P122



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2165B2263W48.P123
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2165 1000).hull (ratio 2263 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨6,by decide⟩,⟨1,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨204599194479535434776110885148972111243,204599194479535434776110885148972111244⟩,⟨442957256048194216290280066347524620840,463007977107188688898338933092123887746⟩,⟨452368818994252846289981167064377337958,452573418188732381724757277949526310072⟩,⟨163539102943953912936087513597386716800,163613069069211241707202885607154870002⟩⟩
def K : DyadicBox := ⟨1792804106033053763998980359810400034346,1795101023578813546625574319127546755825⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-65502787165262985274766908039014528,-62531224448893376029827484072470995⟩
def obs : Array DyadicBox := #[⟨-1431799049233048127885034977947080003,-1282375263774824362303939494179445395⟩,⟨-4283692330383556110050915636554634786,-4110805037663361491754866897243763406⟩,⟨-3042998723960839295764257629447970854,-2955219277203451664770369409906617627⟩,⟨-826764900174419929577626812492134189,-801357586858085496404538185570016096⟩,⟨-75081976231055321172363328403352076,-72334383416910277994275536663683367⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2165B2263W48.P123
