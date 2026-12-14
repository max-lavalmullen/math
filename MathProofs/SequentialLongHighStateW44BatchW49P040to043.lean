import MathProofs.SequentialLongHighStateW44Literals


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P040
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨2,by decide⟩,⟨0,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨33507424177223212518905436722367818015,33507424177223212518905436722367818016⟩,⟨184290832974727668853979901973022999082,184290832974727668853979901973022999088⟩,⟨74084914855840522879299920593155245631,74118422280017746091818826029877613452⟩,⟨67014848354446425037810873444735636030,67014848354446425037810873444735636032⟩⟩
def K : DyadicBox := ⟨379527801146944681403624790170360233327,379535939534959519225251748950403682508⟩
def obs : Array DyadicBox := #[⟨6754839537087149115967332994918518922,6755199880078782567837398272670587991⟩,⟨4804625570090058139040703545691925382,4805014443448841681768322539447637341⟩,⟨2429430858165536659110576547982671957,2429749742851307752479265014382545083⟩,⟨872352286217359403781673262928658742,872506300626693939600787843185655075⟩,⟨222118693072851909338788739712386339,222166571796467339632897037008830366⟩,⟨40034320861430338013803094256855628,40044232336098827905307521389119785⟩,⟨5098307451657703989645557082023164,5099696400933806528727028807343496⟩,⟨457882359023941424025362947334657,458015316408029321559662967351807⟩,⟨28949521699874716379218665702774,28958262618506339125615591087539⟩,⟨1286409016852233711813053127916,1286805018128693379705055729678⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P040


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P041
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨2,by decide⟩,⟨0,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨34549049206964480173769484763985824275,34549049206964480173769484763985824276⟩,⟨190019770638304640955732166201922033512,190019770638304640955732166201922033518⟩,⟨76387947796598465664204330813172657472,76422496845805430144378100297936643299⟩,⟨69098098413928960347538969527971648550,69098098413928960347538969527971648552⟩⟩
def K : DyadicBox := ⟨380096153971515234240934886874938033998,380104819173286883892665199037458821324⟩
def obs : Array DyadicBox := #[⟨6914581172320898362887935108383943372,6914973733383297003902235264497816859⟩,⟨4921378210279088325214378240895631568,4921788133509759155840151100290461295⟩,⟨2491476151877515183692218285038572491,2491812153261868500973510728321360543⟩,⟨896126703315080371250566050230051475,896288877988694341090709585945592767⟩,⟨228626146615759836452532763338342195,228676516852871529537641325877951583⟩,⟨41296008686071824295105996605850100,41306423903292783238487847534471064⟩,⟨5270427870162465384255787353780787,5271885332126831808560127907337945⟩,⟨474324150585160736330337488897358,474463427857607696655257663311567⟩,⟨30045681024786950436194827634653,30054819073092413218796106453387⟩,⟨1337305936804927819989707547177,1337718975508448117110444386936⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P041


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P042
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨2,by decide⟩,⟨1,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨32478006520542255545326069209888827177,32478006520542255545326069209888827178⟩,⟨178629035862982405499293380654388549473,178629035862982405499293380654388549479⟩,⟨71808872416918927010715939023064196888,71841350423439469266261265092274085718⟩,⟨64956013041084511090652138419777654354,64956013041084511090652138419777654356⟩⟩
def K : DyadicBox := ⟨378983999473147496694349877627438322251,378991634525738750089790178036844450939⟩
def obs : Array DyadicBox := #[⟨6592828538518419086759701803313784295,6593158873614852412478232276863085414⟩,⟨4686575751032670545081168178620116765,4686944054202534302767901723445966299⟩,⟨2367030970696918356621684675357868997,2367333120645410999819781005829679597⟩,⟨848597426183710894262750868737968872,848743456111975941924556596826422628⟩,⟨215659574810055097084241698417673861,215705012828710938702213120620308614⟩,⟨38789496826075650347244574500967422,38798914016138500111440300614821185⟩,⟨4929330314102086229910700656219221,4930651886569625944472505851712489⟩,⟨441802339540325094087028448315549,441929063480696038024118854485555⟩,⟨27880362880712881020720911305853,27888710613278373979286376456974⟩,⟨1236848977134108389004377490084,1237228029074854427716024315089⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P042


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P043
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨2,by decide⟩,⟨1,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨35578466863645437147348852276464815114,35578466863645437147348852276464815115⟩,⟨195681567750049904310418687520556483127,195681567750049904310418687520556483133⟩,⟨78663990235520061532788312383263706217,78699568702383706969935661235540171035⟩,⟨71156933727290874294697704552929630228,71156933727290874294697704552929630230⟩⟩
def K : DyadicBox := ⟨380675813649035747152147932437280967083,380685016937782132645176653208790411144⟩
def obs : Array DyadicBox := #[⟨7068224295058632961952031284704194574,7068650724047206694441784013157720208⟩,⟨5034045488685529436596658269345321874,5034476408495533940832858092489236164⟩,⟨2551694279280940484503175396211002444,2552047347366179871699935203374322153⟩,⟨919360235737467276524652781033670862,919530541442516882986678012886453323⟩,⟨235029403516683144252395332334005563,235082253798544531300318151190154790⟩,⟨42545090474945779353656684345352855,42556006366218740909147500946449833⟩,⟨5441674958211268313390756445770196,5443200373063283588698800136013725⟩,⟨490743424495560888218112794546101,490888952287343586420621696728318⟩,⟨31143127213916628092650518853358,31152656572450656140880455364002⟩,⟨1388339650990009879920623720317,1388769397214099753124009696564⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P043
