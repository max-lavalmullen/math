import MathProofs.SequentialMiddleCurvatureReplayW48
import MathProofs.SequentialMiddleObsCacheN5W40Certified



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P168
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1974 1000).hull (ratio 2070 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨8,by decide⟩,⟨4,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨253107381167707293076055738110796891068,253107381167707293076055738110796891069⟩,⟨499633970425054196532134027030713062968,523932279017154096667435377889349564513⟩,⟨559620419761800824991159236962971926151,559873527142968532284235292701082723045⟩,⟨309616633059604364030646407202987810163,309756667719513728283939327332885136182⟩⟩
def K : DyadicBox := ⟨2864674864704979845402109478385251345016,2869561609802647304143275156425984184457⟩
def mask : ℕ := 1267650600228229401496345640959
def R : DyadicBox := ⟨-95141459615633490958575492866223006,-87328808197741859681170889084136779⟩
def obs : Array DyadicBox := #[⟨-3115752806015033974265907183672958135,-2786549226685468167808479503059828103⟩,⟨-7586919692791617987933885634713667890,-6811313710087955007227626977989173223⟩,⟨-5078088309488660683087374341638558968,-4814826620270326315074617951956725698⟩,⟨-1750659970051581817873282060347541123,-1672720398118514024230013037974406984⟩,⟨-177622751902109137248462302067302057,-169434904969109310464580609265191017⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P168



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P169
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1974 1000).hull (ratio 2070 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨8,by decide⟩,⟨4,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨272783549528288514094614109738299435727,272783549528288514094614109738299435728⟩,⟨538474726768841526822768252623403086124,564661947523557224175851207158279831958⟩,⟨603124428007045904663191796631380052392,603397211556574193177286410741118351831⟩,⟨387582697763339208728519998413947186893,387757995229537010270233485523134860890⟩⟩
def K : DyadicBox := ⟨3563991408158668391783662250138065187284,3570776700909944304572984084010475213810⟩
def mask : ℕ := 1267650600228229401129851944959
def R : DyadicBox := ⟨-114281291584802507988635613079206328,-103867129092931190158491840932848256⟩
def obs : Array DyadicBox := #[⟨-4240978268734415716677246801599217593,-3716946415058844876963937115853801202⟩,⟨-9121275271314784329850145793148418926,-8175598566309686435309008410104787085⟩,⟨-5491461660085049394496709949005467126,-5167953833860928405497528979853528466⟩,⟨-2167077536286961619121096611019222023,-2032371190861220639040288082721086387⟩,⟨-250820874978515399588326657313549155,-240315735432944181204486204078346851⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P169



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P170
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1974 1000).hull (ratio 2070 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨8,by decide⟩,⟨5,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨251401665909867151058213407985695366457,251401665909867151058213407985695366458⟩,⟨496266888506077756188913267363762653386,520401448433425002690501754530389408569⟩,⟨555849083326716270989709845056372455236,556100484992626138140768058464358150606⟩,⟨303399112611343357951365490241964222689,303536335186020582446142227234384830669⟩⟩
def K : DyadicBox := ⟨2813106798882881038373014047014403958692,2817859262511521427972608857171245420695⟩
def mask : ℕ := 1267650600228229401496346689535
def R : DyadicBox := ⟨-80414052417343296249628679773678978,-74356525473641513546839670901642937⟩
def obs : Array DyadicBox := #[⟨-3033661102562767824261098941117412903,-2712994155445289994513332345217784409⟩,⟨-7407675773278215843411525382456998368,-6759153542685614483163219434090385109⟩,⟨-5029213700021718380140151269408786324,-4772527410094910439186633822947399820⟩,⟨-1713350742485265750515940573425505350,-1639764686955511817280319131610361758⟩,⟨-172196725621228406553149687421030870,-164237115560684640643805780168670978⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P170



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P171
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1974 1000).hull (ratio 2070 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨8,by decide⟩,⟨5,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨274489264786128656112456439863400960338,274489264786128656112456439863400960339⟩,⟨541841808687817967165989012290353495707,568192778107286318152784830517239987902⟩,⟨606895764442130458664641188537979523307,607170253706916587320753644977842924271⟩,⟨394898918615513166200851340726406997561,395077525091594357139883837940665888115⟩⟩
def K : DyadicBox := ⟨3634916775765712617176380799136161232355,3641902029151896888990867942211205372576⟩
def mask : ℕ := 1267650600228229401128811757567
def R : DyadicBox := ⟨-99631417063393076839026567484351339,-91236352264907188531266694531799424⟩
def obs : Array DyadicBox := #[⟨-4348453053427074106764950569563897071,-3809661391480881703051127411615511883⟩,⟨-9181957735818894266469198792155674135,-8387981971561563622558616975875762056⟩,⟨-5513907795695352524739784886232630345,-5187159471870656226637408492863089010⟩,⟨-2201440388008925261481729641492247970,-2059660047060622545268217275682895539⟩,⟨-258102489438732253939593745848151124,-247456968869626748330609825630438527⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P171
