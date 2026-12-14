import MathProofs.SequentialLongHighStateW44Literals


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P468
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨23,by decide⟩,⟨4,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨315536667866354287031489289227811558943,315536667866354287031489289227811558944⟩,⟨1735451673264948578673191090752963574186,1735451673264948578673191090752963574192⟩,⟨697651572652509328626622818482691356822,697967109320375682913654307771919168385⟩,⟨631073335732708574062978578455623117886,631073335732708574062978578455623117888⟩⟩
def K : DyadicBox := ⟨3031812317707856820548459470459339004232,3037582944908497910268052836542336620858⟩
def obs : Array DyadicBox := #[⟨42405826667590537530399076311879,42943039789446402411623115187892⟩,⟨298314368294762611687340817760516,301729547410553553361004973063780⟩,⟨1589042893689085612420394563494038,1605346040807369385746676177330493⟩,⟨5722712651675968826801348891646081,5773735168530683046918122151543051⟩,⟨12828001816062014908721343695485427,12920510357188539488228644224947902⟩,⟨14917609634896547686637396565452820,14992181712695215996366221036608457⟩,⟨7131775275975700817897585332167267,7150707611517656526417528454420867⟩,⟨1308362936344750609007857537415518,1309621777302347831578727698793757⟩,⟨113362897015066309537546773328127,113381188334604065713587051927261⟩,⟨6250717791957147027784646288619,6253336962127345586593559067532⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P468


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P469
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨23,by decide⟩,⟨4,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨324194181945010024279654972743912678593,324194181945010024279654972743912678594⟩,⟨1783068000697555133538102350091519732261,1783068000697555133538102350091519732267⟩,⟨716793336280417163682317144736790932368,717117530462362173706596799709534845051⟩,⟨648388363890020048559309945487825357186,648388363890020048559309945487825357188⟩⟩
def K : DyadicBox := ⟨3407819241605988316336288026388668908332,3414666725139712231151537530523285304577⟩
def obs : Array DyadicBox := #[⟨17911343913224125771976005844127,18151198944944680045516739932628⟩,⟨135542217040762386760138352382867,137189213258003363168672044600474⟩,⟨775467925468125216568791065563229,783962328866561158282440817103965⟩,⟨3030645561871181369138965149357470,3059831024357503521563499947656873⟩,⟨7564320761196255158341317454959260,7624695013789857665598388272640067⟩,⟨10215024975560022772546433958045987,10274079507539606762795688237146606⟩,⟨5798033932467798987131250891404068,5816970346582758429180975691044873⟩,⟨1210783742578279184748744222131284,1212330875507630401818231598566079⟩,⟨110003684383516289174952885061973,110033640812192650963007050417633⟩,⟨5957429983604869903036914261714,5959131019374917420199607110020⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P469


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P470
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨23,by decide⟩,⟨5,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨314786153152904624543638663972766888114,314786153152904624543638663972766888115⟩,⟨1731323842340975434990012651850217884627,1731323842340975434990012651850217884633⟩,⟨695992184621072124865985086043787589619,696306970774225029490528724707760356511⟩,⟨629572306305809249087277327945533776228,629572306305809249087277327945533776230⟩⟩
def K : DyadicBox := ⟨3001687354145358930143518428627242824097,3007373470850192069767421692727032056893⟩
def obs : Array DyadicBox := #[⟨45640329938685768718544404058286,46215699718650250889746297869751⟩,⟨319028634011098115545251237802133,322661761910862877609411117554868⟩,⟨1688747775076113870287418631886452,1705973147026475522338132774738149⟩,⟨6037631543711994846501675616071411,6091089276158721287542484547848866⟩,⟨13403603531048307326151298351356643,13499374091691360542069666728224040⟩,⟨15382348168364057716407980214700124,15458234370120956339638051668711496⟩,⟨7248179504820838360041435893286847,7267065674061462530782006268324286⟩,⟨1316167504896800076709731534242179,1317401723222891161520613348163917⟩,⟨113670974639894995966572266751500,113688460434305348876144852185774⟩,⟨6280308791041116459782156177735,6283012678344056066169298213438⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P470


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P471
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨23,by decide⟩,⟨5,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨324944696658459686767505597998957349422,324944696658459686767505597998957349423⟩,⟨1787195831621528277221280788994265421821,1787195831621528277221280788994265421827⟩,⟨718452724311854367442954877175694699571,718777669008512827129722382773693656924⟩,⟨649889393316919373535011195997914698844,649889393316919373535011195997914698846⟩⟩
def K : DyadicBox := ⟨3443046354834585260543352680188780198031,3449996723002276155531109433417452318791⟩
def obs : Array DyadicBox := #[⟨16601879861003028424727674121077,16825254860463333385127619812631⟩,⟨126425117388073102233121711994620,127969133887142460968106322059775⟩,⟨727745146510889828566773934807347,735761003140025933671301710739397⟩,⟨2863832768947958789297582241916402,2891589805079397023282237112008013⟩,⟨7212317216319715908418802976741491,7270365708973187797529606809111202⟩,⟨9863763463880088608549818652944921,9921475910029407602408598218059024⟩,⟨5684402078509093175811143608532291,5703291338438381064224842540083939⟩,⟨1201627234314775592432166643026085,1203199415676951965031822244482107⟩,⟨109721632936780308083646119659357,109752773699696079854573392162404⟩,⟨5935982069702959642225272111815,5937608961017199242149321134930⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P471
