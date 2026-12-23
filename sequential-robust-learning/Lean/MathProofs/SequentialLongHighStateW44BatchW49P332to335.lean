import MathProofs.SequentialLongHighStateW44Literals


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P332
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨16,by decide⟩,⟨6,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨218875627981915484940018830696051072782,218875627981915484940018830696051072783⟩,⟨1203815953900535167170103568828280900301,1203815953900535167170103568828280900307⟩,⟨483934013468015137202381634668968921920,484152889095997052687321653499664972997⟩,⟨437751255963830969880037661392102145564,437751255963830969880037661392102145566⟩⟩
def K : DyadicBox := ⟨1018910375104008779513103380789928037282,1019843065586402128590631364701722261218⟩
def obs : Array DyadicBox := #[⟨103132476037529103133769554052084059,103722052590800283168974850359486686⟩,⟨275838806279722402029810818805399967,277087222185519929715161952946476049⟩,⟨530199842549170766719285464875629519,531956487652281526647077119128808212⟩,⟨572560647148412175194344831939962114,573757450944392737222477767074251036⟩,⟨326728074582573541701368765464649059,327067435612067516001327736430840839⟩,⟨101557042965362465258851541001190982,101586924080859288024370515055225157⟩,⟨19073244154900156362183970870151872,19076954456824351855629212824351043⟩,⟨2375767449457793296992673335585811,2376953362111092385115775913330362⟩,⟨198619359263018053327864515640575,198736983719532234902715571542485⟩,⟨10723372575426196453893790426607,10728586842527221611617249244007⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P332


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P333
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨16,by decide⟩,⟨6,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨230297096353723286831635651113882966339,230297096353723286831635651113882966340⟩,⟨1266634029945478077573996081126356314864,1266634029945478077573996081126356314870⟩,⟨509186880038082187184746424612795238575,509417177134435910471578060263909121545⟩,⟨460594192707446573663271302227765932678,460594192707446573663271302227765932680⟩⟩
def K : DyadicBox := ⟨1135448443569736005120298086788209449832,1136599170757189216834202926516249096839⟩
def obs : Array DyadicBox := #[⟨49515437169284882887003369599454441,49834549430888414572945218993440789⟩,⟨151864222162739270617004972850388131,152661851576148300002079276367296502⟩,⟨336918332394921830955720553551294867,338267752474151577139486357882171705⟩,⟨422548892078042206284971717902707223,423675830731595998725124501535978017⟩,⟨273939235697156333239494520901904887,274332148878539440517064425952218100⟩,⟨91853928365299333775718540655355917,91901845899096234396075182058872452⟩,⟨17676433050989867057785903914928703,17678350294895844717957224129632987⟩,⟨2218410672087307907800905888708186,2219413072987914703446286988793350⟩,⟨190190689301981367276233671185707,190310892095069716810832094117012⟩,⟨10674693715521589403392607431483,10680702993258671607291369677711⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P333


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P334
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨16,by decide⟩,⟨7,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨218378016359176781994668476678297719418,218378016359176781994668476678297719419⟩,⟨1201079089975472300970676621730637456799,1201079089975472300970676621730637456805⟩,⟨482833794170139864990212001935716257633,483052172186499041772206670412394555356⟩,⟨436756032718353563989336953356595438836,436756032718353563989336953356595438838⟩⟩
def K : DyadicBox := ⟨1014241292355186262439581505713949605231,1015165490237546920190138209087634635077⟩
def obs : Array DyadicBox := #[⟨106348643072072344355953620796285240,106953294477798790385040688826673352⟩,⟨282708345543453021497566822842104610,283979156332598716299392603472806931⟩,⟨540001335351950248881067261338403879,541774960427191068737335725613589821⟩,⟨579489919277705392826841968560087132,580687800721886803065613926809642880⟩,⟨329006988079902334919990592668944933,329343648933289131719729941436636820⟩,⟨101976962145521077174694569308187130,102006119910209145680725290540561761⟩,⟨19134977343906002261903603875868153,19138792637134845580192055165953075⟩,⟨2382238798180878508659186829047105,2383430983770692506393554213643172⟩,⟨198905554238939096073452695042964,199022932726812597365946120962185⟩,⟨10721338363879832347737352372069,10726518231863342441732612727059⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P334


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P335
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨16,by decide⟩,⟨7,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨230794707976461989776986005131636319703,230794707976461989776986005131636319704⟩,⟨1269370893870540943773423028223999758366,1269370893870540943773423028223999758372⟩,⟨510287099335957459396916057346047902863,510517894043933921386693043351179539186⟩,⟨461589415952923979553972010263272639406,461589415952923979553972010263272639408⟩⟩
def K : DyadicBox := ⟨1140961165462049739805824471837388503565,1142122484477792784556635869820504542862⟩
def obs : Array DyadicBox := #[⟨47898062350989774330342019809842566,48208297254366456185627366251764538⟩,⟨147759696257146491683118751506574822,148540562612036826474034798596215170⟩,⟨329846576033093927664990344820073354,331178066271279377489136344046464603⟩,⟨416464257570692213746945254397577261,417586258957033277972260657903390903⟩,⟨271626938899311542199742946070533334,272021743732542015636664773690493466⟩,⟨91427037815544482935380969653671548,91475759090205631972164068168805925⟩,⟨17616972490162932832161605710408276,17618870732637461172979571407973468⟩,⟨2211317733012635010776429349929290,2212310555202239539708668357923926⟩,⟨189747944446085086329272662080304,189868108636650471007852606270359⟩,⟨10668205182479510731928407986258,10674248468108440716212372706876⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P335
