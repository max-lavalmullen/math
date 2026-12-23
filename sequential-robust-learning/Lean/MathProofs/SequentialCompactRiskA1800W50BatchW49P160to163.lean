import MathProofs.SequentialCompactRiskA1800W50Scalar


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P160
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨8,by decide⟩,⟨0,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨169375282703306534926640209567635571713,169375282703306534926640209567635571714⟩,⟨304875508865951762867952377221744029083,304875508865951762867952377221744029086⟩,⟨374488750057010748722801503354042249057,374658125339714055257728143563609884632⟩,⟨338750565406613069853280419135271143426,338750565406613069853280419135271143428⟩⟩
def K : DyadicBox := ⟨678797511144118825992506360379558194100,679496204094720159173020358757124580514⟩
def obs : Array DyadicBox := #[⟨3621409246119429380788305896730350588,3629050401169669500427866364360811383⟩,⟨1371150631586751585056852366604184831,1375040833407954141861752969075539152⟩,⟨734626252203088372252674505202184359,736595248593338004046655878808381567⟩,⟨382056000400085451983754517872473729,383006954175084961402000306564923160⟩,⟨85403492118400184374831349087114681,85654512255829871465797648492607341⟩,⟨9340298436007791721272724925101189,9374276715536248581322472965307940⟩,⟨579839446932547774473553250310397,582388658308943305182134999541787⟩]
def chunk (j : Fin 7) : DyadicBox := obs[j.val]?.getD (integer 0)
theorem checked_T : shiftAffineDataW41 A B (compactRiskTimeBoxW50 p) = T := by decide +kernel
theorem checked_K : compactRiskCoeffW50 B W p = some K := by decide +kernel
theorem checked00 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 0 = some (chunk 0) := by decide +kernel
theorem checked01 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 1 = some (chunk 1) := by decide +kernel
theorem checked02 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 2 = some (chunk 2) := by decide +kernel
theorem checked03 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 3 = some (chunk 3) := by decide +kernel
theorem checked04 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 4 = some (chunk 4) := by decide +kernel
theorem checked05 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 5 = some (chunk 5) := by decide +kernel
theorem checked06 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 6 = some (chunk 6) := by decide +kernel
theorem chunks (j : Fin 7) :
    compactRiskChunkW50 T K NarrowObsCacheN7W40.table j = some (chunk j) := by
  fin_cases j
  · exact checked00
  · exact checked01
  · exact checked02
  · exact checked03
  · exact checked04
  · exact checked05
  · exact checked06

theorem checkedRow :
    compactRiskRowW50 (shiftAffineDataW41 A B (compactRiskTimeBoxW50 p)) K
      NarrowObsCacheN7W40.table p = some (row p) := by
  rw [checked_T, compactRiskRow_from_chunks_w50 _ _ _ _ _ chunks]
  decide +kernel

theorem checked : ∃ K, compactRiskCoeffW50 B W p = some K ∧
      compactRiskRowW50 (shiftAffineDataW41 A B (compactRiskTimeBoxW50 p)) K
        NarrowObsCacheN7W40.table p = some (row p) := ⟨K,checked_K,checkedRow⟩
#print axioms checked
end MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P160


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P161
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨8,by decide⟩,⟨0,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨170907084217631928536734397864132639742,170907084217631928536734397864132639743⟩,⟨307632751591737471366121916155438751535,307632751591737471366121916155438751538⟩,⟨377875563205184193994719753677597266469,378046470289401825923256488075461399112⟩,⟨341814168435263857073468795728265279484,341814168435263857073468795728265279486⟩⟩
def K : DyadicBox := ⟨686307550951287536613753090605173103571,687020813455299561848241398883287051099⟩
def obs : Array DyadicBox := #[⟨3738777170694089937238640260939797908,3746692123563391217855075786203268655⟩,⟨1382584718792335560804669992307902514,1386534077936706079547074501341213615⟩,⟨733451401215764788774788650466165117,735420117145047262531391356097810034⟩,⟨387596213442178651009741071390078846,388556643067991700610210791909800422⟩,⟨86722395657029126556209128212536320,86977172154892559196021230026835559⟩,⟨9422839116665743334923372306215387,9457230004694528895365647287012311⟩,⟨579179227461906079255284088466110,581739569980517285395748831635553⟩]
def chunk (j : Fin 7) : DyadicBox := obs[j.val]?.getD (integer 0)
theorem checked_T : shiftAffineDataW41 A B (compactRiskTimeBoxW50 p) = T := by decide +kernel
theorem checked_K : compactRiskCoeffW50 B W p = some K := by decide +kernel
theorem checked00 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 0 = some (chunk 0) := by decide +kernel
theorem checked01 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 1 = some (chunk 1) := by decide +kernel
theorem checked02 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 2 = some (chunk 2) := by decide +kernel
theorem checked03 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 3 = some (chunk 3) := by decide +kernel
theorem checked04 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 4 = some (chunk 4) := by decide +kernel
theorem checked05 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 5 = some (chunk 5) := by decide +kernel
theorem checked06 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 6 = some (chunk 6) := by decide +kernel
theorem chunks (j : Fin 7) :
    compactRiskChunkW50 T K NarrowObsCacheN7W40.table j = some (chunk j) := by
  fin_cases j
  · exact checked00
  · exact checked01
  · exact checked02
  · exact checked03
  · exact checked04
  · exact checked05
  · exact checked06

theorem checkedRow :
    compactRiskRowW50 (shiftAffineDataW41 A B (compactRiskTimeBoxW50 p)) K
      NarrowObsCacheN7W40.table p = some (row p) := by
  rw [checked_T, compactRiskRow_from_chunks_w50 _ _ _ _ _ chunks]
  decide +kernel

theorem checked : ∃ K, compactRiskCoeffW50 B W p = some K ∧
      compactRiskRowW50 (shiftAffineDataW41 A B (compactRiskTimeBoxW50 p)) K
        NarrowObsCacheN7W40.table p = some (row p) := ⟨K,checked_K,checkedRow⟩
#print axioms checked
end MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P161


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P162
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨8,by decide⟩,⟨1,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨167861433208187480553729374990460585186,167861433208187480553729374990460585187⟩,⟨302150579774737464996712874982829053334,302150579774737464996712874982829053337⟩,⟨371141628823302519504295648103908353846,371309490256510706984849377478898814434⟩,⟨335722866416374961107458749980921170372,335722866416374961107458749980921170374⟩⟩
def K : DyadicBox := ⟨671521583668387033504914863088804685136,672206233075823243891391169094232044795⟩
def obs : Array DyadicBox := #[⟨3507043108956594322472280528297238960,3514419335735489621000410459053879007⟩,⟨1359859252130445122075182572766505807,1363690889810137588980188120252566460⟩,⟨735489600483449122607715058324748743,737457821117266423042595363723372048⟩,⟨376718966928062383120046720043066552,377660642277864085726487884242736729⟩,⟨84144272440057164748834100417109520,84391695971107736059683442337319829⟩,⟨9262696707762370638494400991681924,9296283606624339144202854223247334⟩,⟨580717338432567340646062792431981,583256559002210401144160999642222⟩]
def chunk (j : Fin 7) : DyadicBox := obs[j.val]?.getD (integer 0)
theorem checked_T : shiftAffineDataW41 A B (compactRiskTimeBoxW50 p) = T := by decide +kernel
theorem checked_K : compactRiskCoeffW50 B W p = some K := by decide +kernel
theorem checked00 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 0 = some (chunk 0) := by decide +kernel
theorem checked01 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 1 = some (chunk 1) := by decide +kernel
theorem checked02 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 2 = some (chunk 2) := by decide +kernel
theorem checked03 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 3 = some (chunk 3) := by decide +kernel
theorem checked04 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 4 = some (chunk 4) := by decide +kernel
theorem checked05 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 5 = some (chunk 5) := by decide +kernel
theorem checked06 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 6 = some (chunk 6) := by decide +kernel
theorem chunks (j : Fin 7) :
    compactRiskChunkW50 T K NarrowObsCacheN7W40.table j = some (chunk j) := by
  fin_cases j
  · exact checked00
  · exact checked01
  · exact checked02
  · exact checked03
  · exact checked04
  · exact checked05
  · exact checked06

theorem checkedRow :
    compactRiskRowW50 (shiftAffineDataW41 A B (compactRiskTimeBoxW50 p)) K
      NarrowObsCacheN7W40.table p = some (row p) := by
  rw [checked_T, compactRiskRow_from_chunks_w50 _ _ _ _ _ chunks]
  decide +kernel

theorem checked : ∃ K, compactRiskCoeffW50 B W p = some K ∧
      compactRiskRowW50 (shiftAffineDataW41 A B (compactRiskTimeBoxW50 p)) K
        NarrowObsCacheN7W40.table p = some (row p) := ⟨K,checked_K,checkedRow⟩
#print axioms checked
end MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P162


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P163
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨8,by decide⟩,⟨1,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨172420933712750982909645232441307626269,172420933712750982909645232441307626270⟩,⟨310357680682951769237361418394353727283,310357680682951769237361418394353727287⟩,⟨381222684438892423213225608927731161680,381395105372605174196135254160172469310⟩,⟨344841867425501965819290464882615252538,344841867425501965819290464882615252540⟩⟩
def K : DyadicBox := ⟨693878736723173456412730831241266707450,694606762814738912714188259649610922759⟩
def obs : Array DyadicBox := #[⟨3856334935168284666354406152350192774,3864526112604953403296339164758395464⟩,⟨1393950339856808439424258797640953410,1397958098984107930019371658014836265⟩,⟨731993134052658259479427740739935633,733960520171773760954551626894573965⟩,⟨393212001000646638686036974409609557,394181884062158653226056168886013456⟩,⟨88071119383012365688795139613270805,88329726853479772962651033468165617⟩,⟨9508452901330643392720323834075771,9543268340211225130451997699444106⟩,⟨578750803663853373431741511466545,581323165666423519994056208700624⟩]
def chunk (j : Fin 7) : DyadicBox := obs[j.val]?.getD (integer 0)
theorem checked_T : shiftAffineDataW41 A B (compactRiskTimeBoxW50 p) = T := by decide +kernel
theorem checked_K : compactRiskCoeffW50 B W p = some K := by decide +kernel
theorem checked00 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 0 = some (chunk 0) := by decide +kernel
theorem checked01 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 1 = some (chunk 1) := by decide +kernel
theorem checked02 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 2 = some (chunk 2) := by decide +kernel
theorem checked03 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 3 = some (chunk 3) := by decide +kernel
theorem checked04 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 4 = some (chunk 4) := by decide +kernel
theorem checked05 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 5 = some (chunk 5) := by decide +kernel
theorem checked06 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 6 = some (chunk 6) := by decide +kernel
theorem chunks (j : Fin 7) :
    compactRiskChunkW50 T K NarrowObsCacheN7W40.table j = some (chunk j) := by
  fin_cases j
  · exact checked00
  · exact checked01
  · exact checked02
  · exact checked03
  · exact checked04
  · exact checked05
  · exact checked06

theorem checkedRow :
    compactRiskRowW50 (shiftAffineDataW41 A B (compactRiskTimeBoxW50 p)) K
      NarrowObsCacheN7W40.table p = some (row p) := by
  rw [checked_T, compactRiskRow_from_chunks_w50 _ _ _ _ _ chunks]
  decide +kernel

theorem checked : ∃ K, compactRiskCoeffW50 B W p = some K ∧
      compactRiskRowW50 (shiftAffineDataW41 A B (compactRiskTimeBoxW50 p)) K
        NarrowObsCacheN7W40.table p = some (row p) := ⟨K,checked_K,checkedRow⟩
#print axioms checked
end MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P163
