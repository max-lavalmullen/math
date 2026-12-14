import MathProofs.SequentialLongHighStateW44Literals


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P000
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨0,by decide⟩,⟨0,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨6284834823548135441835468127826361098,6284834823548135441835468127826361099⟩,⟨34566591529514744930095074703044986039,34566591529514744930095074703044986045⟩,⟨13895769794864927461898220030624084387,13902054629688475597340055498751910751⟩,⟨12569669647096270883670936255652722196,12569669647096270883670936255652722198⟩⟩
def K : DyadicBox := ⟨370947859784240206061286105394291046523,370948139623625419880799174588288683483⟩
def obs : Array DyadicBox := #[⟨1413212979120036369763145559347250925,1413220483612625684506021925786622507⟩,⟨996769640509576008906544699043956336,996785031067478719233082812483312507⟩,⟨495808082557120087237573957486013245,495820832098999579501540881558990301⟩,⟨173880927818506747027137626250203325,173887180462973021068618030060467105⟩,⟨42978343630199193976305777654925610,42980327591728913120985454022155080⟩,⟨7483539168155125404357450864169899,7483960559954645192310362418214264⟩,⟨917475445156238889548545807783767,917536354008069655183372467609784⟩,⟨79152110702869370138736692431314,79158156542534435854483119085845⟩,⟨4802323583924090260279655230169,4802737927890707902716355538414⟩,⟨204785602919355083867624513665,204805275596216692520936522114⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P000


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P001
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨0,by decide⟩,⟨0,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨7326459853289403096699516169444367359,7326459853289403096699516169444367360⟩,⟨40295529193091717031847338931944020474,40295529193091717031847338931944020480⟩,⟨16198802735622870246802630250641496230,16206129195476159649899329766810940601⟩,⟨14652919706578806193399032338888734718,14652919706578806193399032338888734720⟩⟩
def K : DyadicBox := ⟨371058894120937305084979124885912274850,371059274520037677729147196680179254395⟩
def obs : Array DyadicBox := #[⟨1645108895136712244038702408473761304,1645119192771201712161362037262476970⟩,⟨1160439453622199819439460756056963631,1160460339356434702363776088753705577⟩,⟨577328254352020024180099996750989136,577345553095832434892977145086210981⟩,⟨202527202131729192730941019102892683,202535683589675337418482110314964337⟩,⟨50077614237904553946700079092753344,50080304464631707140391485459205995⟩,⟨8723753756758315275934221213918702,8724324909809950899521877338905369⟩,⟨1070119949558262843272554694925561,1070202461993087527260024879817394⟩,⟨92380566999010242787189463722204,92388752209094745045058592883269⟩,⟨5609022444575075719569982993158,5609583014729388547126074107045⟩,⟨239380753481576214490579251779,239407347845225780903205499183⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P001


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P002
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨0,by decide⟩,⟨1,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨5255417166867178468256100615347370260,5255417166867178468256100615347370261⟩,⟨28904794417769481575408553384410536430,28904794417769481575408553384410536436⟩,⟨11619727355943331593314238460533035644,11624982773110198771782494561148383018⟩,⟨10510834333734356936512201230694740520,10510834333734356936512201230694740522⟩⟩
def K : DyadicBox := ⟨370854848868232238682414599698986003898,370855044494217126113236129636022134455⟩
def obs : Array DyadicBox := #[⟨1183136004668896179496889669094662080,1183141210448697186995814875548504290⟩,⟨834426323469062485130803075052877336,834437097713839950055111838752510555⟩,⟨414991106343115245860402671909838456,415000033035422860224039316376601836⟩,⟨145504045743403787673454251859691765,145508424543202262995882148852549585⟩,⟨35953140600875355111328783157008991,35954530399698581402859816352487156⟩,⟨6257841808894175921598530171682316,6258137109413304626076401069287132⟩,⟨766847580132560907566753944193683,766890282329351176176464257195518⟩,⟨66121280134265378437067919159875,66125520960460533442414420705491⟩,⟨4009238971714933197651265671958,4009529783096570906397437859380⟩,⟨170848027754014093532624548044,170861844410429268771017777242⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P002


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P003
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨0,by decide⟩,⟨1,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨8355877509970360070278883681923358197,8355877509970360070278883681923358198⟩,⟨45957326304836980386533860250578470083,45957326304836980386533860250578470089⟩,⟨18474845174544466115386611820732544973,18483201052054436475456890704414468334⟩,⟨16711755019940720140557767363846716394,16711755019940720140557767363846716396⟩⟩
def K : DyadicBox := ⟨371185364217969983222185347725801682023,371185859193039284155057983551221200022⟩
def obs : Array DyadicBox := #[⟨1873242492934770963159888125524355214,1873256033532558346047418876938964842⟩,⟨1321503781321394152769704922331317833,1321530905357989582894198923556637989⟩,⟨657600316984950436002752960972693432,657622778229754095313109942970375297⟩,⟨230760885994996059100830896571510741,230771895344786872257815916687034952⟩,⟨57083143122493464695072315556422366,57086633794499567908743431487208943⟩,⟨9949426574607946746104485710428446,9950167302373186199177290599953077⟩,⟨1221241342986198114558556571088649,1221348289912358783547147601116194⟩,⟨105503479497556684265693623798815,105514081263458215064831246545442⟩,⟨6411087732021333421644891947466,6411813227021311468310856590980⟩,⟨273861959321499314895356742826,273896347301494213285009938548⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P003
