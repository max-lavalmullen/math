import MathProofs.SequentialMiddleCurvatureReplayW48
import MathProofs.SequentialMiddleObsCacheN5W40Certified



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2070B2165W48.P168
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2070 1000).hull (ratio 2165 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨8,by decide⟩,⟨4,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨253107381167707293076055738110796891068,253107381167707293076055738110796891069⟩,⟨523932279017154096667435377889349564510,547977480228086289509660673009875269165⟩,⟨559620419761800824991159236962971926151,559873527142968532284235292701082723045⟩,⟨309616633059604364030646407202987810163,309756667719513728283939327332885136182⟩⟩
def K : DyadicBox := ⟨2864674864704979845402109478385251345016,2869561609802647304143275156425984184457⟩
def mask : ℕ := 1267650600228229401496611979263
def R : DyadicBox := ⟨-93905518529604642214188624672037716,-86239830295524286411771305079504329⟩
def obs : Array DyadicBox := #[⟨-3134364743868247485940585285470461176,-2804226645383895737765716969067637541⟩,⟨-7585648499926901769335251189219907998,-6827859835921086541535231728371372068⟩,⟨-4857530867712056725109939808865276738,-4618482484304005304258088823299499509⟩,⟨-1717192269365634908923846197980531574,-1624724242644254932367018960429952726⟩,⟨-184256710989661232810893345035173258,-176856032620661950193548548498544684⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2070B2165W48.P168



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2070B2165W48.P169
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2070 1000).hull (ratio 2165 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨8,by decide⟩,⟨4,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨272783549528288514094614109738299435727,272783549528288514094614109738299435728⟩,⟨564661947523557224175851207158279831954,590576384728744633014839547583418278352⟩,⟨603124428007045904663191796631380052392,603397211556574193177286410741118351831⟩,⟨387582697763339208728519998413947186893,387757995229537010270233485523134860890⟩⟩
def K : DyadicBox := ⟨3563991408158668391783662250138065187284,3570776700909944304572984084010475213810⟩
def mask : ℕ := 1267650600228229401479791771647
def R : DyadicBox := ⟨-112314355170527344868150934001902302,-103120958360449936512427050295386675⟩
def obs : Array DyadicBox := #[⟨-4178422916686008926057895355526887852,-3723749014782955603608829824356863280⟩,⟨-9169554704414228773066761117155877401,-8344135564662999690918676840826787134⟩,⟨-5216874538392018918265654216570903278,-4941438330656890912249339754393498265⟩,⟨-2078381645734602376374610422041238945,-1938690303025434689290936848050397627⟩,⟨-262266413311832139468974950774199829,-246284917926762952614405657559679387⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2070B2165W48.P169



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2070B2165W48.P170
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2070 1000).hull (ratio 2165 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨8,by decide⟩,⟨5,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨251401665909867151058213407985695366457,251401665909867151058213407985695366458⟩,⟨520401448433425002690501754530389408565,544284606694862382041032028289030468383⟩,⟨555849083326716270989709845056372455236,556100484992626138140768058464358150606⟩,⟨303399112611343357951365490241964222689,303536335186020582446142227234384830669⟩⟩
def K : DyadicBox := ⟨2813106798882881038373014047014403958692,2817859262511521427972608857171245420695⟩
def mask : ℕ := 1267650600228229401496681185279
def R : DyadicBox := ⟨-79078676569432774833081733478179057,-73696773937069111129190609315440183⟩
def obs : Array DyadicBox := #[⟨-3053714985253869322329022752848474879,-2732509204866007147514810157187244982⟩,⟨-7345758484419283515018877381481392429,-6819731723602569931535586702214980404⟩,⟨-4814686783915318797912171101902387459,-4580541441242840117263022988189522611⟩,⟨-1675026945365505856915197368777017942,-1602036953598051412556785969641158092⟩,⟨-178691144040606121963144983974971654,-171460680310121542572274397445159885⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2070B2165W48.P170



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2070B2165W48.P171
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2070 1000).hull (ratio 2165 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨8,by decide⟩,⟨5,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨274489264786128656112456439863400960338,274489264786128656112456439863400960339⟩,⟨568192778107286318152784830517239987898,594269258261968540483468192304263079135⟩,⟨606895764442130458664641188537979523307,607170253706916587320753644977842924271⟩,⟨394898918615513166200851340726406997561,395077525091594357139883837940665888115⟩⟩
def K : DyadicBox := ⟨3634916775765712617176380799136161232355,3641902029151896888990867942211205372576⟩
def mask : ℕ := 1267650600228229401445432033279
def R : DyadicBox := ⟨-98419255338581083493053782144981960,-90131367080478200395538459012947566⟩
def obs : Array DyadicBox := #[⟨-4278299519497166570549605460282914093,-3810625064587356643129657093323916886⟩,⟨-9358077543386484941396982258842874878,-8462005146817022684229349274248527504⟩,⟨-5236606367573658936446156147779134986,-4960339688698958691870302871778694532⟩,⟨-2099531646105737239419841906480530670,-1967102671811471517729381980417305331⟩,⟨-269720499447316761534739768145626983,-253353749233641384119114204108933309⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2070B2165W48.P171
