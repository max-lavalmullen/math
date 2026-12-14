import MathProofs.SequentialLongHighStateW44Literals


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P372
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨18,by decide⟩,⟨6,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨246098217335590562017088799290592529699,246098217335590562017088799290592529700⟩,⟨1353540195345748091093988396098258913344,1353540195345748091093988396098258913350⟩,⟨544123158528990732619783335231500083164,544369256746326323181800424030790675697⟩,⟨492196434671181124034177598581185059398,492196434671181124034177598581185059400⟩⟩
def K : DyadicBox := ⟨1330996230192799028795117364592943064326,1332536699379190841716071140476911385515⟩
def obs : Array DyadicBox := #[⟨16422061904358540240173773340449993,16545086352070786291073776457181581⟩,⟨60165873796526204518783820257786258,60545475755223660653526013225006940⟩,⟨161696574572550272453296932454044080,162513476730992354879198023099563561⟩,⟨251944188193765382715709338295662619,252852494920778830503952406677494090⟩,⟨201196976708551001753327429311222272,201625515682562715130461893015146352⟩,⟨77964665837210503540596156722167943,78037769474175342110327181538995933⟩,⟨15865225344385120472914589365499934,15868363856646785920909777828570076⟩,⟨1995873554926025261547877996532239,1996524738727997579381113867300405⟩,⟨173806070627666343501789798289442,173917888886367768130201536968176⟩,⟨10278451436137942092684234118759,10285411247646568531530892551153⟩]
def chunk (j : Fin 10) : DyadicBox := obs[j.val]?.getD (integer 0)
theorem checked_T : shiftAffineDataW41 A B (highTimeBoxW44 p) = T := by decide +kernel
theorem checked_K : longHighCoeffW44 B W p = some K := by decide +kernel

theorem checked00 :
    longHighChunkW44 T K ObsCacheN10W40.table 0 = some (chunk 0) := by decide +kernel

theorem checked01 :
    longHighChunkW44 T K ObsCacheN10W40.table 1 = some (chunk 1) := by decide +kernel

theorem checked02 :
    longHighChunkW44 T K ObsCacheN10W40.table 2 = some (chunk 2) := by decide +kernel

theorem checked03 :
    longHighChunkW44 T K ObsCacheN10W40.table 3 = some (chunk 3) := by decide +kernel

theorem checked04 :
    longHighChunkW44 T K ObsCacheN10W40.table 4 = some (chunk 4) := by decide +kernel

theorem checked05 :
    longHighChunkW44 T K ObsCacheN10W40.table 5 = some (chunk 5) := by decide +kernel

theorem checked06 :
    longHighChunkW44 T K ObsCacheN10W40.table 6 = some (chunk 6) := by decide +kernel

theorem checked07 :
    longHighChunkW44 T K ObsCacheN10W40.table 7 = some (chunk 7) := by decide +kernel

theorem checked08 :
    longHighChunkW44 T K ObsCacheN10W40.table 8 = some (chunk 8) := by decide +kernel

theorem checked09 :
    longHighChunkW44 T K ObsCacheN10W40.table 9 = some (chunk 9) := by decide +kernel

theorem allChunks (j : Fin 10) :
    longHighChunkW44 T K ObsCacheN10W40.table j = some (chunk j) := by
  fin_cases j
  · exact checked00
  · exact checked01
  · exact checked02
  · exact checked03
  · exact checked04
  · exact checked05
  · exact checked06
  · exact checked07
  · exact checked08
  · exact checked09

theorem cert :
    ∃ K, longHighCoeffW44 B W p = some K ∧
      longHighRowW44 (shiftAffineDataW41 A B (highTimeBoxW44 p)) K ObsCacheN10W40.table p = some (row p) := by
  refine ⟨K,checked_K,?_⟩
  rw [checked_T,longHighRow_from_chunks_w44 _ _ _ _ _ allChunks]
  decide +kernel

#print axioms cert
end MathProofs.SequentialRobustLearning.LongHighStateW44.P372


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P373
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨18,by decide⟩,⟨6,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨257519685707398363908705619708424423255,257519685707398363908705619708424423256⟩,⟨1416358271390691001497880908396334327902,1416358271390691001497880908396334327908⟩,⟨569376025099057782602148125175326399816,569633544784765180966056830795034824243⟩,⟨515039371414796727817411239416848846510,515039371414796727817411239416848846512⟩⟩
def K : DyadicBox := ⟨1502827177106861869992181393400833545154,1504731817639400418712202171251140327505⟩
def obs : Array DyadicBox := #[⟨6955677192423265513539369179068477,7013240158170071758438561934561864⟩,⟨28733729519719996376396929733048061,28937792376776708351360321027474561⟩,⟨88004357327232962588404222980538200,88519761812725744329294251086180931⟩,⟨160472997583521672741658379936812872,161174885515210318971079506975244791⟩,⟨151664535836749317752759367044747992,152081715268023871458172275467175909⟩,⟨67315038521295578057803419585239591,67404560946623762587061474944307023⟩,⟨14633954420961451518769473222708564,14639562822577090334449949621676344⟩,⟨1850308248966485890135594465964301,1850669668363933053725343647638960⟩,⟨160284643160906004785906956983700,160381336840231040458942920471934⟩,⟨9751727043439976752989229780932,9759043379910825635292154926404⟩]
def chunk (j : Fin 10) : DyadicBox := obs[j.val]?.getD (integer 0)
theorem checked_T : shiftAffineDataW41 A B (highTimeBoxW44 p) = T := by decide +kernel
theorem checked_K : longHighCoeffW44 B W p = some K := by decide +kernel

theorem checked00 :
    longHighChunkW44 T K ObsCacheN10W40.table 0 = some (chunk 0) := by decide +kernel

theorem checked01 :
    longHighChunkW44 T K ObsCacheN10W40.table 1 = some (chunk 1) := by decide +kernel

theorem checked02 :
    longHighChunkW44 T K ObsCacheN10W40.table 2 = some (chunk 2) := by decide +kernel

theorem checked03 :
    longHighChunkW44 T K ObsCacheN10W40.table 3 = some (chunk 3) := by decide +kernel

theorem checked04 :
    longHighChunkW44 T K ObsCacheN10W40.table 4 = some (chunk 4) := by decide +kernel

theorem checked05 :
    longHighChunkW44 T K ObsCacheN10W40.table 5 = some (chunk 5) := by decide +kernel

theorem checked06 :
    longHighChunkW44 T K ObsCacheN10W40.table 6 = some (chunk 6) := by decide +kernel

theorem checked07 :
    longHighChunkW44 T K ObsCacheN10W40.table 7 = some (chunk 7) := by decide +kernel

theorem checked08 :
    longHighChunkW44 T K ObsCacheN10W40.table 8 = some (chunk 8) := by decide +kernel

theorem checked09 :
    longHighChunkW44 T K ObsCacheN10W40.table 9 = some (chunk 9) := by decide +kernel

theorem allChunks (j : Fin 10) :
    longHighChunkW44 T K ObsCacheN10W40.table j = some (chunk j) := by
  fin_cases j
  · exact checked00
  · exact checked01
  · exact checked02
  · exact checked03
  · exact checked04
  · exact checked05
  · exact checked06
  · exact checked07
  · exact checked08
  · exact checked09

theorem cert :
    ∃ K, longHighCoeffW44 B W p = some K ∧
      longHighRowW44 (shiftAffineDataW41 A B (highTimeBoxW44 p)) K ObsCacheN10W40.table p = some (row p) := by
  refine ⟨K,checked_K,?_⟩
  rw [checked_T,longHighRow_from_chunks_w44 _ _ _ _ _ allChunks]
  decide +kernel

#print axioms cert
end MathProofs.SequentialRobustLearning.LongHighStateW44.P373


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P374
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨18,by decide⟩,⟨7,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨245600605712851859071738445272839176334,245600605712851859071738445272839176335⟩,⟨1350803331420685224894561449000615469837,1350803331420685224894561449000615469843⟩,⟨543022939231115460407613702498247418874,543268539836828312266685440943520258054⟩,⟨491201211425703718143476890545678352668,491201211425703718143476890545678352670⟩⟩
def K : DyadicBox := ⟨1324139547412015860742472761975010369965,1325665885927860128063736208640021651041⟩
def obs : Array DyadicBox := #[⟨17028760903147638807879986331230692,17155757556615831687392149914592430⟩,⟨62053457559841628823078240679536881,62442856606640947945463760772706715⟩,⟨165794743107435574982954370412913128,166626668705743158721207941836736366⟩,⟨256554709351808383657667594487430748,257471459614609819084652872527617437⟩,⟨203439101439994326431089994916174471,203867381952819238232457247140645020⟩,⟨78415460484006463679277967291645952,78487797218980885986594428712361754⟩,⟨15919956233314317601634331100195189,15923005730593695491282907036630186⟩,⟨2002614925340013542590595516399884,2003278308284737323144493735024566⟩,⟨174378558583394534739816367040607,174490871167706896405068508323256⟩,⟨10296965334808440659701078555449,10303901439670954535873183722541⟩]
def chunk (j : Fin 10) : DyadicBox := obs[j.val]?.getD (integer 0)
theorem checked_T : shiftAffineDataW41 A B (highTimeBoxW44 p) = T := by decide +kernel
theorem checked_K : longHighCoeffW44 B W p = some K := by decide +kernel

theorem checked00 :
    longHighChunkW44 T K ObsCacheN10W40.table 0 = some (chunk 0) := by decide +kernel

theorem checked01 :
    longHighChunkW44 T K ObsCacheN10W40.table 1 = some (chunk 1) := by decide +kernel

theorem checked02 :
    longHighChunkW44 T K ObsCacheN10W40.table 2 = some (chunk 2) := by decide +kernel

theorem checked03 :
    longHighChunkW44 T K ObsCacheN10W40.table 3 = some (chunk 3) := by decide +kernel

theorem checked04 :
    longHighChunkW44 T K ObsCacheN10W40.table 4 = some (chunk 4) := by decide +kernel

theorem checked05 :
    longHighChunkW44 T K ObsCacheN10W40.table 5 = some (chunk 5) := by decide +kernel

theorem checked06 :
    longHighChunkW44 T K ObsCacheN10W40.table 6 = some (chunk 6) := by decide +kernel

theorem checked07 :
    longHighChunkW44 T K ObsCacheN10W40.table 7 = some (chunk 7) := by decide +kernel

theorem checked08 :
    longHighChunkW44 T K ObsCacheN10W40.table 8 = some (chunk 8) := by decide +kernel

theorem checked09 :
    longHighChunkW44 T K ObsCacheN10W40.table 9 = some (chunk 9) := by decide +kernel

theorem allChunks (j : Fin 10) :
    longHighChunkW44 T K ObsCacheN10W40.table j = some (chunk j) := by
  fin_cases j
  · exact checked00
  · exact checked01
  · exact checked02
  · exact checked03
  · exact checked04
  · exact checked05
  · exact checked06
  · exact checked07
  · exact checked08
  · exact checked09

theorem cert :
    ∃ K, longHighCoeffW44 B W p = some K ∧
      longHighRowW44 (shiftAffineDataW41 A B (highTimeBoxW44 p)) K ObsCacheN10W40.table p = some (row p) := by
  refine ⟨K,checked_K,?_⟩
  rw [checked_T,longHighRow_from_chunks_w44 _ _ _ _ _ allChunks]
  decide +kernel

#print axioms cert
end MathProofs.SequentialRobustLearning.LongHighStateW44.P374


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P375
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨18,by decide⟩,⟨7,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨258017297330137066854055973726177776620,258017297330137066854055973726177776621⟩,⟨1419095135315753867697307855493977771410,1419095135315753867697307855493977771416⟩,⟨570476244396933054814317757908579064106,570734261694263191881171813882305241886⟩,⟨516034594660274133708111947452355553240,516034594660274133708111947452355553242⟩⟩
def K : DyadicBox := ⟨1510987445057608758454383308793824851520,1512909840279081056915618641067154059942⟩
def obs : Array DyadicBox := #[⟨6692551802521460955928104605201866,6748169505588265650519164487493225⟩,⟨27787517319001748632768009435914744,27985832888001852007673912263023808⟩,⟨85577331056901329773594990061517582,86081580565594059578892070797137133⟩,⟨157107505795789087287438452470721349,157800170354025263944011827778131886⟩,⟨149613427810123125643740958021912366,150029356410612631808959796353174255⟩,⟨66837687501710319348659352907894634,66927855265914410318482429761184332⟩,⟨14580858997390944247025873490953573,14586593470151859567230079455097944⟩,⟨1844414911042334967277001240433052,1844763448631053958863850009242958⟩,⟨159692038617858617833084666982960,159787925463215408871012766046878⟩,⟨9724648412340084373041951991751,9731970651214435972387037284027⟩]
def chunk (j : Fin 10) : DyadicBox := obs[j.val]?.getD (integer 0)
theorem checked_T : shiftAffineDataW41 A B (highTimeBoxW44 p) = T := by decide +kernel
theorem checked_K : longHighCoeffW44 B W p = some K := by decide +kernel

theorem checked00 :
    longHighChunkW44 T K ObsCacheN10W40.table 0 = some (chunk 0) := by decide +kernel

theorem checked01 :
    longHighChunkW44 T K ObsCacheN10W40.table 1 = some (chunk 1) := by decide +kernel

theorem checked02 :
    longHighChunkW44 T K ObsCacheN10W40.table 2 = some (chunk 2) := by decide +kernel

theorem checked03 :
    longHighChunkW44 T K ObsCacheN10W40.table 3 = some (chunk 3) := by decide +kernel

theorem checked04 :
    longHighChunkW44 T K ObsCacheN10W40.table 4 = some (chunk 4) := by decide +kernel

theorem checked05 :
    longHighChunkW44 T K ObsCacheN10W40.table 5 = some (chunk 5) := by decide +kernel

theorem checked06 :
    longHighChunkW44 T K ObsCacheN10W40.table 6 = some (chunk 6) := by decide +kernel

theorem checked07 :
    longHighChunkW44 T K ObsCacheN10W40.table 7 = some (chunk 7) := by decide +kernel

theorem checked08 :
    longHighChunkW44 T K ObsCacheN10W40.table 8 = some (chunk 8) := by decide +kernel

theorem checked09 :
    longHighChunkW44 T K ObsCacheN10W40.table 9 = some (chunk 9) := by decide +kernel

theorem allChunks (j : Fin 10) :
    longHighChunkW44 T K ObsCacheN10W40.table j = some (chunk j) := by
  fin_cases j
  · exact checked00
  · exact checked01
  · exact checked02
  · exact checked03
  · exact checked04
  · exact checked05
  · exact checked06
  · exact checked07
  · exact checked08
  · exact checked09

theorem cert :
    ∃ K, longHighCoeffW44 B W p = some K ∧
      longHighRowW44 (shiftAffineDataW41 A B (highTimeBoxW44 p)) K ObsCacheN10W40.table p = some (row p) := by
  refine ⟨K,checked_K,?_⟩
  rw [checked_T,longHighRow_from_chunks_w44 _ _ _ _ _ allChunks]
  decide +kernel

#print axioms cert
end MathProofs.SequentialRobustLearning.LongHighStateW44.P375
