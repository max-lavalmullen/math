import MathProofs.SequentialMiddleCurvatureReplayW48
import MathProofs.SequentialMiddleObsCacheN5W40Certified



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P108
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1974 1000).hull (ratio 2070 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨5,by decide⟩,⟨4,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨160303099280178621222408117902132833398,160303099280178621222408117902132833399⟩,⟨316438317979072598293033624738810213127,331827415509969745930384804057414965136⟩,⟨354430152508474931522744348681615694642,354590455607755110143966756799517827479⟩,⟨78656679684458699892102108421083285236,78692254844876817802501069121409419699⟩⟩
def K : DyadicBox := ⟨1274532781525750886570431463563454391142,1275771792763489273041842792666152768062⟩
def mask : ℕ := 1267650600228228838546749784063
def R : DyadicBox := ⟨-23677453463253092848290067624676326,-22810863671493872308072784101633923⟩
def obs : Array DyadicBox := #[⟨-611069018827552365460311395853306453,-555661882324315256175088145977107034⟩,⟨-2055134789739566681174638533003793102,-1981771720779428120685631605927153471⟩,⟨-1394694101527530541879270881973790743,-1367172015682254981741408938499478012⟩,⟨-318872588729531282199881917099546418,-314609329646703484259068952736900915⟩,⟨-27404414827180839664110486059065907,-26658294978026439180442352877428266⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P108



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P109
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1974 1000).hull (ratio 2070 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨5,by decide⟩,⟨4,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨179979267640759842240966489529635378057,179979267640759842240966489529635378058⟩,⟨355279074322859928583667850331500236284,372557084016372873438800633326345232581⟩,⟨397934160753720011194776908350023820883,398114140021360771037017874839553456265⟩,⟨111321049851822635179429397828576348692,111371398585360320677022988691456754102⟩⟩
def K : DyadicBox := ⟨1468019614887758929975996562570720249031,1469634638977807279339161252201916952899⟩
def mask : ℕ := 1267650600228193372699684241407
def R : DyadicBox := ⟨-35390190785836506256932969635106154,-33930407111482977549315029843295325⟩
def obs : Array DyadicBox := #[⟨-913760799249165350546422306914698570,-823323211355265615547059183492574922⟩,⟨-3022762290434862259173439272449606170,-2901948470821661124389680320010318972⟩,⟨-2109159104908065962206594619582740003,-2058218959573376641102153955554504687⟩,⟨-499444334148411005952449176509425248,-491322418218068360622131338571852474⟩,⟨-42184951471569099670171230243377216,-40783305315765512990155441674602804⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P109



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P110
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1974 1000).hull (ratio 2070 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨5,by decide⟩,⟨5,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨158597384022338479204565787777031308787,158597384022338479204565787777031308788⟩,⟨313071236060096157949812865071859803545,328296584926240651953451180698454809192⟩,⟨350658816073390377521294956775016223727,350817413457412716000499522562793255040⟩,⟨76172447713266587014292894455375554681,76206899295226454308283981246174005865⟩⟩
def K : DyadicBox := ⟨1259981865000366124211272020243052531191,1261193628370666208843954020295380408401⟩
def mask : ℕ := 1267650600228229260759214850047
def R : DyadicBox := ⟨-19645529200549150028323652258151486,-18927139700883340169867046692108114⟩
def obs : Array DyadicBox := #[⟨-588104801622677941908818536917695382,-535253391754558315883698365628656926⟩,⟨-1978780095947757915536146066361933238,-1908927659231906095729447114411126036⟩,⟨-1340982270412423598023512666295730185,-1313424889699943308583512458679638918⟩,⟨-305950590724534570281634421278156095,-301862980538223045362118716315053623⟩,⟨-26358189157810216358116132876148307,-25654045039205477083090064049001299⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P110



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P111
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1974 1000).hull (ratio 2070 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨5,by decide⟩,⟨5,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨181684982898599984258808819654736902668,181684982898599984258808819654736902669⟩,⟨358646156241836368926888609998450645866,376087914600101967415734256685305388525⟩,⟨401705497188804565196226300256623291798,401887182171703165180485109076278028705⟩,⟨114516205613781951899800651727566341314,114567999465258108368321592773123811397⟩⟩
def K : DyadicBox := ⟨1487261311111719207547044550568582958180,1488915046062263279191899189327998562207⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-31480555655301410813718666556121923,-30182686218037975095747955985313737⟩
def obs : Array DyadicBox := #[⟨-943578884288143310863812312162601305,-849618190843182792548078376905759623⟩,⟨-3112934075023640034699827647163678139,-2987529819506426550259113832614715942⟩,⟨-2174173064949421773439566440875742507,-2127529090995356050759665255708871096⟩,⟨-520155767099735894047617761161035115,-507515993112974661861567370695118016⟩,⟨-43736942171456391668613413531323835,-42261102078022690797960610619605313⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P111
