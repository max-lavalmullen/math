import MathProofs.SequentialLongHighStateW44Literals


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P360
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨18,by decide⟩,⟨0,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨251288139006623829135465185478699473347,251288139006623829135465185478699473348⟩,⟨1382084764536431060245058520132847103408,1382084764536431060245058520132847103414⟩,⟨555598075343645286218513525093404535570,555849363482651910047648990278883235047⟩,⟨502576278013247658270930370957398946694,502576278013247658270930370957398946696⟩⟩
def K : DyadicBox := ⟨1405535709483619003108544242382878361889,1407231826559424274518339957853717569568⟩
def obs : Array DyadicBox := #[⟨11184144026205447959822431992866991,11271882259402069831344851540066831⟩,⟨43309205532686715162493253499179697,43597939059425676913007430557223373⟩,⟨123631829465798106451923548292826817,124301120689960978701791004428644963⟩,⟨206971872027344011273171162524348626,207788574914800337980769921223096479⟩,⟨178173996612468037863148947096576871,178601512616054028647718743460701712⟩,⟨73198670866647499558969238759309966,73279559977964090073002888789304731⟩,⟨15301061146071819393847585153225684,15305207894348999492960447966544318⟩,⟨1927403158591168710099874752458815,1927924535853115874800934560445220⟩,⟨167719631089940032127175285306733,167825438126224310020606970535769⟩,⟨10062648205542172968790563377608,10069818362502394016179112413469⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P360


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P361
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨18,by decide⟩,⟨0,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨252329764036365096790329233520317479607,252329764036365096790329233520317479608⟩,⟨1387813702200008032346810784361746137838,1387813702200008032346810784361746137844⟩,⟨557901108284403229003417935313421947410,558153438048439594100208264546942264894⟩,⟨504659528072730193580658467040634959214,504659528072730193580658467040634959216⟩⟩
def K : DyadicBox := ⟨1421186267585208773271963602411002780655,1422915526821650779440558280881500821304⟩
def obs : Array DyadicBox := #[⟨10341286483323077103083549982506823,10423152219670110301248415334242523⟩,⟨40486014960067398750850549658828412,40758853840380886130191535957530108⟩,⟨116958888514995775198947590876770124,117600641448965214545194279800078108⟩,⟨198632382692339919950340579407757370,199430113388731578056942110425727917⟩,⟨173646196414119400488895131580947765,174072677731247556487422411895614410⟩,⟨72227525774685311353766191552176763,72309920709245465100882811407011436⟩,⟨15189016857419714876832583820858365,15193391836924703608165522855527327⟩,⟨1914105193718688816988538248005281,1914600067502172419860655772049818⟩,⟨166480466560802001179916837615905,166584886545443836779412549813902⟩,⟨10014472595700221926210266276229,10021675939381897417632549386993⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P361


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P362
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨18,by decide⟩,⟨1,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨250258721349942872161885817966220482508,250258721349942872161885817966220482509⟩,⟨1376422967424685796890371998814212653794,1376422967424685796890371998814212653800⟩,⟨553322032904723690349929543523313486825,553572291626073633222091429341279707311⟩,⟨500517442699885744323771635932440965016,500517442699885744323771635932440965018⟩⟩
def K : DyadicBox := ⟨1390300474553444998968085514059733929384,1391964480731496820552334041832882309059⟩
def obs : Array DyadicBox := #[⟨12079627535075646160037846833600418,12173539217746843701689356650382425⟩,⟨46271056387247281380975818722155494,46576237959424359784855784842352952⟩,⟨130531475736642183546980616490817221,131228683643575440864889452606845148⟩,⟨215439066034720784096819505320690845,216274364915167732557618094434050270⟩,⟨182682014328243627589088272334044251,183110278871967084307654900366679208⟩,⟨74153571458064724807985076279030979,74232951664546756191420576903251064⟩,⟨15412121042191840912120674966099178,15416051258520412491426389298594393⟩,⟨1940698386160490356955430016114091,1941245830394430603492777081408314⟩,⟨168940082563804257705437715081990,169047202817484068558838129854508⟩,⟨10108692091484307198670129883748,10115826301268086147915696560923⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P362


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P363
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨18,by decide⟩,⟨1,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨253359181693046053763908601032796470445,253359181693046053763908601032796470446⟩,⟨1393475499311753295701497305680380587447,1393475499311753295701497305680380587453⟩,⟨560177150723324824872001916883512996153,560430509905017870925765825484545792627⟩,⟨506718363386092107527817202065592940890,506718363386092107527817202065592940892⟩⟩
def K : DyadicBox := ⟨1436889281354392715027612518046767154348,1438651950888786901526756373772949386208⟩
def obs : Array DyadicBox := #[⟨9566810418636870670126882414893759,9643223138272304363055905838431883⟩,⟨37859149929286037038229261510824278,38116997590506336391535557472260569⟩,⟨110659674580663973425888446379334982,111274921265340211373504996254616494⟩,⟨190615556256136827940189992462522518,191394412231213609993803331828137915⟩,⟨169206809102929189596004540325554322,169631993566069526281096812971019738⟩,⟨71262880314378052129461341058756188,71346741035008514298615962724836316⟩,⟨15078567954299581335867285022541721,15083172691414894814868216475504992⟩,⟨1901120616509733307765014695898427,1901589186759491465626899581908116⟩,⟨165252820426226934731735525346183,165355813556291516061142277180328⟩,⟨9965321681545392535965914336324,9972554540906051313010500087450⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P363
