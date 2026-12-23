import MathProofs.SequentialLongHighStateW44Literals


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P472
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨23,by decide⟩,⟨6,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨314154690719778254709763720776946171990,314154690719778254709763720776946171991⟩,⟨1727850798958780400903700464273203945945,1727850798958780400903700464273203945951⟩,⟨694596021181429721163287586637827986269,694910175872149499417997350358604932445⟩,⟨628309381439556509419527441553892343980,628309381439556509419527441553892343982⟩⟩
def K : DyadicBox := ⟨2976627866438292080506072298766408479290,2982243891870241719987518950300743185189⟩
def obs : Array DyadicBox := #[⟨48544849549588436387641513628038,49154317769990077208374812485626⟩,⟨337514673185397800044284209802040,341341268751636108898578327959711⟩,⟨1777169989723319816421535236191491,1795208207579122769670135021124759⟩,⟨6314760272809640401795186379911337,6370344070780539034719891485929359⟩,⟨13904552731640949106238330000306857,14003127741172914024473649906038579⟩,⟨15780410018173689442971638542170782,15857393709812520070395718589408513⟩,⟨7346073535141078110113797690310147,7364915514592051422425905788870978⟩,⟨1322659782848006868169620584936178,1323873359985780391631547850514124⟩,⟨113933208807673178780073674813453,113950020312450789047437212901336⟩,⟨6305737238818978662834241981086,6308512970062808979514961614665⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P472


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P473
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨23,by decide⟩,⟨6,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨325576159091586056601380541194778065546,325576159091586056601380541194778065547⟩,⟨1790668875003723311307592976571279360503,1790668875003723311307592976571279360509⟩,⟨719848887751496771145652376581654302921,720174463910588357202253757122849080991⟩,⟨651152318183172113202761082389556131092,651152318183172113202761082389556131094⟩⟩
def K : DyadicBox := ⟨3473031385152799159389219891349713603938,3480069585685575634415124499131033807064⟩
def obs : Array DyadicBox := #[⟨15572269061119049275767466609671,15782625445623551037285869005546⟩,⟨119212728754488165639982164010733,120674864256150067311362698265013⟩,⟨689763430733021941441018836755137,697396233469837429460407087323693⟩,⟨2730114261092015762862314866939167,2756718115278552101323957578884069⟩,⟨6927303473275887128980186908558793,6983449137964798667674147830011522⟩,⟨9575023854975818677556959199508545,9631611430610873078275727118845980⟩,⟨5589191357018271597262545563675742,5608034983766215431941201708462782⟩,⟨1193833277116875097554138969229096,1195426493878208777291964738355045⟩,⟨109484488629625719321699208492648,109516673885677051183347742551551⟩,⟨5918399054705882619499944501494,5919964248764925900619458532837⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P473


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P474
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨23,by decide⟩,⟨7,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨313657079097039551764413366759192818625,313657079097039551764413366759192818626⟩,⟨1725113935033717534704273517175560502437,1725113935033717534704273517175560502443⟩,⟨693495801883554448951117953904575321979,693809458962651488502882367271334514802⟩,⟨627314158194079103528826733518385637250,627314158194079103528826733518385637252⟩⟩
def K : DyadicBox := ⟨2957062774228467869988891738053982051046,2962624209167672039421869906497018198778⟩
def obs : Array DyadicBox := #[⟨50958438644296250557825997475189,51596129766370751346995163911952⟩,⟨352798434154317240212031045044635,356784284613318052638237150865629⟩,⟨1849899685046051861674112257170014,1868603120360416126894533965109762⟩,⟨6541261774865999078599549044563374,6598571934283259650815647949890935⟩,⟨14310275308459331027286105703416126,14411098845191412044866357179970250⟩,⟨16098617106504457565686666130910852,16176459857393822495713237733308715⟩,⟨7423171633263107385560465120524389,7441975396707507475903375444188100⟩,⟨1327729022742489248226533203369097,1328926385370743095213191799608141⟩,⟨114141867286036356418649374915915,114158245860119213348746291259021⟩,⟨6326118873242718198630139753440,6328951571925185017265910188719⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P474


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P475
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨23,by decide⟩,⟨7,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨326073770714324759546730895212531418911,326073770714324759546730895212531418912⟩,⟨1793405738928786177507019923668922804010,1793405738928786177507019923668922804016⟩,⟨720949107049372043357822009314906967212,721275180820086368117368740210119498634⟩,⟨652147541428649519093461790425062837822,652147541428649519093461790425062837824⟩⟩
def K : DyadicBox := ⟨3496885834548704373581389851559752369057,3503994077586563246385347505651787880514⟩
def obs : Array DyadicBox := #[⟨14804674871718077395992305767424,15005288630041923572413703533459⟩,⟨113808983465686532406583576020330,115209516445517690633331322137263⟩,⟨661165690283242146542272065635541,668508731855734921027243777509135⟩,⟨2628844224793570782181198628348584,2654569692746077740590418083446226⟩,⟨6709686860794276891979131027817840,6764367382714060059818416097768339⟩,⟨9351837856999116638821965510534983,9407542221895599936565746602968828⟩,⟨5514435473090471142567831365884328,5533239307632787169448260270690922⟩,⟨1187633251704877267875457413879968,1189243012830473976088872271017502⟩,⟨109297614440704695709776039253782,109330631650063378569941465656197⟩,⟨5904836915170341804278209665281,5906353930027683934898639052391⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P475
