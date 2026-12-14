import MathProofs.SequentialMiddleCurvatureReplayW48
import MathProofs.SequentialMiddleObsCacheN5W40Certified



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2070B2165W48.P204
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2070 1000).hull (ratio 2165 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨10,by decide⟩,⟨2,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨319034732406311752400638430199127170530,319034732406311752400638430199127170531⟩,⟨660401896081065327469321550512193242996,690710195659664943947382201381110324201⟩,⟨705385793350355284557811569170270174041,705704828082761596310212207600469301215⟩,⟨620045772374395341626560929365732868991,620326209177821119709612291161013616568⟩⟩
def K : DyadicBox := ⟨6351456372180149005359374380839020205939,6366876178518689024709117198891817551866⟩
def mask : ℕ := 1267650600228229395997802889215
def R : DyadicBox := ⟨-198958745161935636744282972015881361,-178044816481693128604829105911970312⟩
def obs : Array DyadicBox := #[⟨-7218872032321519862973036809786900335,-6225477642424171815900938478549478222⟩,⟨-15092026502834168685790780708988925408,-13660238024148941961233697647461837642⟩,⟨-5556505664151195668475821194858694740,-5071979110728014494287657524221691304⟩,⟨-2425532064808551003498492539125201302,-2153453154092154633309861340356466668⟩,⟨-510809275146475990062829208484623246,-454603033827084181933072190098996994⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2070B2165W48.P204



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2070B2165W48.P205
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2070 1000).hull (ratio 2165 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨10,by decide⟩,⟨2,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨330595240806388950574894911261521233157,330595240806388950574894911261521233158⟩,⟨684332148469225127690032466311348952634,715738696345832077994647482881193469788⟩,⟨730946077422925969721092648799223446509,731276672663732358671667543710484967746⟩,⟨689921444856207147998713261403883215049,690233485310687567332950580834640285713⟩⟩
def K : DyadicBox := ⟨7442554846937543759082674248252990084848,7461693758783103745082906490809587046912⟩
def mask : ℕ := 1267650600228229398197832777727
def R : DyadicBox := ⟨-219099161810679631174315180262152824,-193356645759942940004402450565731196⟩
def obs : Array DyadicBox := #[⟨-7998707093345667945130502076543443994,-6795570326546226137803307824745759512⟩,⟨-17345734223834439759214666057476333098,-15442770888621048953893927616276417234⟩,⟨-5660932482850451163327051387694674908,-5127654381458655340905014583042386225⟩,⟨-2357460018997179334428316993204262380,-2058927014958840311129746613888945031⟩,⟨-559147457988101138754182170334652046,-511479075441942292889027164939201117⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2070B2165W48.P205



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2070B2165W48.P206
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2070 1000).hull (ratio 2165 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨10,by decide⟩,⟨3,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨316913212397003481834286016944960100594,316913212397003481834286016944960100595⟩,⟨656010349661797207396972055076067408228,686117104839512538171229226685838617789⟩,⟨700695112609774698335606383465306782413,701012025822171701817440669482251742517⟩,⟨607758287518955713330371840409045155094,608033166889158768831651972403802751287⟩⟩
def K : DyadicBox := ⟨6173119567397564570283745126590289173369,6187946963307471683507577156286039518272⟩
def mask : ℕ := 1267650600228229379505128472575
def R : DyadicBox := ⟨-181196377873616778389018768266456009,-162451101007793779103058246500201811⟩
def obs : Array DyadicBox := #[⟨-7073098969056782310794268676117808655,-6114564632033968529435280445161841881⟩,⟨-14721162162124874885481005211921494224,-13351464851970928155698613933287754510⟩,⟨-5547201003755209733863518837991981886,-5062707271132719423409255052863673550⟩,⟨-2430903414337624650938913150277455124,-2164932408775586224137515543827822492⟩,⟨-498433512544597993289388454446462108,-445530270901888407429431772404845724⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2070B2165W48.P206



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2070B2165W48.P207
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2070 1000).hull (ratio 2165 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨10,by decide⟩,⟨3,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨332716760815697221141247324515688303094,332716760815697221141247324515688303095⟩,⟨688723694888493247762381961747474787403,720331787165984483770800457576465176202⟩,⟨735636758163506555943297834504186838140,735969474924322253164439081828702526447⟩,⟨703289106354132365133298730229788575664,703607192788485206546746626534731944546⟩⟩
def K : DyadicBox := ⟨7666954415168795725405322249702164463075,7686876975752786146932298587821809246226⟩
def mask : ℕ := 1267650600228229398197832777727
def R : DyadicBox := ⟨-206690781811617976366637036483178294,-181888186457845931238935589149117552⟩
def obs : Array DyadicBox := #[⟨-8137701860661422219456703424535384357,-6892427784329259400932269572932476250⟩,⟨-17787708980971450554312152197411310014,-15802154235447830618549813468891043250⟩,⟨-5689435497530747150538491836134628628,-5142144510922341756932852483427713406⟩,⟨-2338213923713273902920180453856015449,-2036256066752083946659046995318308143⟩,⟨-576852517795693356370554183786102265,-513390511090786238333127504114311691⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2070B2165W48.P207
