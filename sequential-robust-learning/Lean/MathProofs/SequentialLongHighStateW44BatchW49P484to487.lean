import MathProofs.SequentialLongHighStateW44Literals


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P484
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨24,by decide⟩,⟨2,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨330933407734502710595770689449406153448,330933407734502710595770689449406153449⟩,⟨1820133742539764908276738791971733843964,1820133742539764908276738791971733843970⟩,⟨731693764500985493127248994372637005273,732024697908719995837844765062086411430⟩,⟨661866815469005421191541378898812306896,661866815469005421191541378898812306898⟩⟩
def K : DyadicBox := ⟨3740690119057978064913736026007601577580,3748522526736474346849874062718002515884⟩
def obs : Array DyadicBox := #[⟨8996713761346120883127745889178,9122373087129062147913855905919⟩,⟨72019626605965052255988899454800,72935003029376332238227984180837⟩,⟨435145435173906919497139372916538,440150820000859486687020180397485⟩,⟨1807609837825569539300585651969224,1826028813210394115354584438120388⟩,⟨4880202878767953703540318515745145,4922098165979988390305247960752919⟩,⟨7368607019838901587195139628860395,7415895556233495565066549900275492⟩,⟨4799663889055473309171837415892371,4817903753486675404567261824631243⟩,⟨1124372153490749983656371847086571,1126140921353406876488443466541929⟩,⟨107455727740047082645286108531593,107497370667222099349462696851321⟩,⟨5785360736128509363280674405319,5786427169116406165317406614368⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P484


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P485
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨24,by decide⟩,⟨2,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨336020031430536677792443541116859541004,336020031430536677792443541116859541005⟩,⟨1848110172867951727858439476142727475522,1848110172867951727858439476142727475528⟩,⟨742940289492916594599092669409376445159,743276309524347131276885112950493304704⟩,⟨672040062861073355584887082233719082008,672040062861073355584887082233719082010⟩⟩
def K : DyadicBox := ⟨4018398437699151298863667357475969349770,4027073243006138479893123402709295339096⟩
def obs : Array DyadicBox := #[⟨5295817503620046559962786821585,5372129511429177289034460662580⟩,⟨44219045274286845555206277889021,44800041832698935775734243575936⟩,⟨278267716884636980763483825666862,281585354774418456282640278213706⟩,⟨1208844725861733828162903839863230,1221675929658190210306006621047655⟩,⟨3453142592039200912467208700348735,3484362424116359298922295558867575⟩,⟨5653193661123624235985250952756060,5692257630687642719719954918341442⟩,⟨4089761914136423126556765474867724,4107086589071925526783357254329981⟩,⟨1052944904580470090131822706324418,1054870989861803816096074411827010⟩,⟨105437927712228026855639301182466,105489616921308855776544866193124⟩,⟨5683117069312607868320424496089,5683771758204395785675718666353⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P485


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P486
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨24,by decide⟩,⟨3,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨329999938930407071546575627617572642676,329999938930407071546575627617572642677⟩,⟨1814999664117238893506165951896649534718,1814999664117238893506165951896649534724⟩,⟨729629864975130035189478712662453112956,729959864914060442261025288290070685602⟩,⟨659999877860814143093151255235145285352,659999877860814143093151255235145285354⟩⟩
def K : DyadicBox := ⟨3692289282530845550720336780807518709190,3699976748536287346269755574058666873334⟩
def obs : Array DyadicBox := #[⟨9906165750777940857832710239368,10043730275667340524554376560466⟩,⟨78686754257289867243014819143380,79680728933000804298300805003201⟩,⟨471871536560709596714532516717666,477263275174269980966148193338720⟩,⟨1943913225626151843276959051214692,1963570024324390884371040758011680⟩,⟨5192778980952748327977675440351286,5236923159111427202805579997867326⟩,⟨7722504903613826428712525487671863,7771374601958487628759845014407842⟩,⟨4934539489856664318034533172600646,4952912024142581925002096584507473⟩,⟨1136905740571485581284568630070400,1138644445249871470402057246179886⟩,⟨107813668497137589561622837483288,107853579011603464542231187914120⟩,⟨5806554569775000613927950303416,5807704813531641479324116158272⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P486


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P487
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨24,by decide⟩,⟨3,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨336953500234632316841638602948693051776,336953500234632316841638602948693051777⟩,⟨1853244251290477742629012316217811784768,1853244251290477742629012316217811784774⟩,⟨745004189018772052536862951119560337476,745341142519006684853704589722509030532⟩,⟨673907000469264633683277205897386103552,673907000469264633683277205897386103554⟩⟩
def K : DyadicBox := ⟨4072040083501091930559704834863789869390,4080879650642197777672037964313393059956⟩
def obs : Array DyadicBox := #[⟨4800462098493004993558849744450,4870029582235606039912528762890⟩,⟨40393285631295011824410315626479,40927222432673801159997309914080⟩,⟨256087268450943958983335313435149,259160319805650143422163697218940⟩,⟨1121541958128489005897301244963067,1133534196347199033173458763536272⟩,⟨3236300017687869465656440929521086,3265830442737055329473596568328408⟩,⟨5375610813765564540883999602474752,5413247412692437945722602626219293⟩,⟨3964656794951495922514525593455184,3981780257121499419373097051969367⟩,⟨1039279803469243307000971423368396,1041233214508796738822252579173248⟩,⟨105051149901324641349325810748453,105104770998974894354794704546324⟩,⟨5666584368499074897036713138062,5667188268059072072980323282674⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P487
