import MathProofs.SequentialMiddleCurvatureReplayW48
import MathProofs.SequentialMiddleObsCacheN5W40Certified



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P204
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1974 1000).hull (ratio 2070 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨10,by decide⟩,⟨2,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨319034732406311752400638430199127170530,319034732406311752400638430199127170531⟩,⟨629774561770059399238860261213077034626,660401896081065327469321550512193243000⟩,⟨705385793350355284557811569170270174041,705704828082761596310212207600469301215⟩,⟨620045772374395341626560929365732868991,620326209177821119709612291161013616568⟩⟩
def K : DyadicBox := ⟨6351456372180149005359374380839020205939,6366876178518689024709117198891817551866⟩
def mask : ℕ := 1267650600228229313169627021311
def R : DyadicBox := ⟨-201735150526608290006021538433320718,-178738897440644297878464580483881214⟩
def obs : Array DyadicBox := #[⟨-7657326278228282799917268858476140382,-6697950696434050044697287962116936787⟩,⟨-14699182825247248923212712021435312260,-12962367998847319768729676632916296510⟩,⟨-5673603009208960302055198916750921860,-5145353868134722937627525781523070425⟩,⟨-2695896655743159589305753385313391877,-2400651271283393257345972255962556263⟩,⟨-507593142805288150463769055710859389,-466888067841213265250714516851880130⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P204



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P205
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1974 1000).hull (ratio 2070 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨10,by decide⟩,⟨2,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨330595240806388950574894911261521233157,330595240806388950574894911261521233158⟩,⟨652595005351811788434842554830242914251,684332148469225127690032466311348952638⟩,⟨730946077422925969721092648799223446509,731276672663732358671667543710484967746⟩,⟨689921444856207147998713261403883215049,690233485310687567332950580834640285713⟩⟩
def K : DyadicBox := ⟨7442554846937543759082674248252990084848,7461693758783103745082906490809587046912⟩
def mask : ℕ := 1267650600228229397076108115967
def R : DyadicBox := ⟨-220866803774251364188623740282522069,-195033404331352403034907175137255805⟩
def obs : Array DyadicBox := #[⟨-8646693282666716718754522114571026429,-7478555783400451767604572005755446724⟩,⟨-16687913226809226037818667113279238194,-14723716683152080981255683179212375005⟩,⟨-5605053333170546453832686908418326448,-5144647177986305596568972627010816127⟩,⟨-2667165955675831497487497829162034431,-2330977566899837355026758125335707860⟩,⟨-588830270952925148857701172272790555,-518108265923738923681147805489632584⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P205



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P206
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1974 1000).hull (ratio 2070 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨10,by decide⟩,⟨3,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨316913212397003481834286016944960100594,316913212397003481834286016944960100595⟩,⟨625586681271684873140880597449351238572,656010349661797207396972055076067408232⟩,⟨700695112609774698335606383465306782413,701012025822171701817440669482251742517⟩,⟨607758287518955713330371840409045155094,608033166889158768831651972403802751287⟩⟩
def K : DyadicBox := ⟨6173119567397564570283745126590289173369,6187946963307471683507577156286039518272⟩
def mask : ℕ := 1267650600228229313170700238847
def R : DyadicBox := ⟨-183013476918600614937724357936047817,-163731843550994324881513323672663355⟩
def obs : Array DyadicBox := #[⟨-7507296758389750227221963916329388121,-6529021170225610183536074567866684899⟩,⟨-14187097623483966126656928072531232342,-12816970950938758972007908845369434322⟩,⟨-5679267177413742749216795368708330582,-5155411558514481617435304464258770218⟩,⟨-2693085578382645888220335009228240170,-2406392165242328900982489960070469418⟩,⟨-507617816092446711400563944715831202,-445365373402564067209876060672290802⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P206



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P207
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1974 1000).hull (ratio 2070 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨10,by decide⟩,⟨3,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨332716760815697221141247324515688303094,332716760815697221141247324515688303095⟩,⟨656782885850186314532822218593968710307,688723694888493247762381961747474787407⟩,⟨735636758163506555943297834504186838140,735969474924322253164439081828702526447⟩,⟨703289106354132365133298730229788575664,703607192788485206546746626534731944546⟩⟩
def K : DyadicBox := ⟨7666954415168795725405322249702164463075,7686876975752786146932298587821809246226⟩
def mask : ℕ := 1267650600228229395976596488191
def R : DyadicBox := ⟨-208500587215560909272709096912908770,-183296999551216829838765857166317970⟩
def obs : Array DyadicBox := #[⟨-8829646816158910468439103109716251014,-7618738853666588167647846848805269767⟩,⟨-17106298600695878406185553854371083734,-15059423586557354672659645701600778331⟩,⟨-5654308709960137416316465381256328749,-5093650554260545908090290831645158524⟩,⟨-2653935815184241962222418306098924671,-2311520128888064655565336021433296331⟩,⟨-588070249624218905533471838609229613,-538397328211315679833569290794048817⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P207
