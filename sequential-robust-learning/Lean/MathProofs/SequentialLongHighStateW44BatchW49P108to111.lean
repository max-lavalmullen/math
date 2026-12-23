import MathProofs.SequentialLongHighStateW44Literals


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P108
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨5,by decide⟩,⟨4,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨70533363683278593337859571876938446695,70533363683278593337859571876938446696⟩,⟨387933500258032263358227645323161456822,387933500258032263358227645323161456828⟩,⟨155949267103728969870007513419910905642,156019800467412248463345372991787844092⟩,⟨141066727366557186675719143753876893390,141066727366557186675719143753876893392⟩⟩
def K : DyadicBox := ⟨411679150205237273158200451595772374587,411718268214925250319997088234145048050⟩
def obs : Array DyadicBox := #[⟨9467887983964757350864271532213284200,9470558241328470226733897908867914574⟩,⟨7064270352370822505881465030862608892,7065769133497895356013484021066619398⟩,⟨3882572324565208811770329524857567935,3883353617077075156623728306718375962⟩,⟨1542670755036535722045819120404130013,1543063377398457590472956192833474552⟩,⟨435488272344941473313654903886132701,435614411826498123436559728743395943⟩,⟨86242935936367853759215641819826101,86269499493749220409506413069415478⟩,⟨11888914322801844654013260241706134,11892619684214515726174751173035203⟩,⟨1136292298929724916777351876430896,1136636787350720862934035597743303⟩,⟨75180642487726549731720317196908,75202098469304364373512195609241⟩,⟨3443377522137124950962647406305,3444277274491780631081641280073⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P108


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P109
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨5,by decide⟩,⟨4,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨79190877761934330586025255393039566345,79190877761934330586025255393039566346⟩,⟨435549827690638818223138904661717614897,435549827690638818223138904661717614903⟩,⟨175091030731636804925701839674010481188,175170221609398739256287864929403520758⟩,⟨158381755523868661172050510786079132690,158381755523868661172050510786079132692⟩⟩
def K : DyadicBox := ⟨423099200433365481107574824195708092122,423149879263435770941440822434060998560⟩
def obs : Array DyadicBox := #[⟨9224802891102254681478581749860090530,9228261539070898656578798155019238544⟩,⟨7031223130363475070137649498184731780,7033141542046251169438696085775776339⟩,⟨3996383091966433510091091507090744292,3997153663679972626492523801925693167⟩,⟨1644880662336511822717201880314342246,1645285514712519943736561586332919892⟩,⟨478689666605720733572235816611886733,478826323194410967556671452082510654⟩,⟨97027596209771828304557805234093275,97057368526285838710658095715333061⟩,⟨13592532211513822433789077304588535,13596758242679238950625044309877068⟩,⟨1312106374035075616712577881897560,1312500221003445445185099611928917⟩,⟨87257434663571967347692327609341,87281719796818123432243518575431⟩,⟨4002650094191673831840058938247,4003648637293741612275581724305⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P109


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P110
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨5,by decide⟩,⟨5,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨69782848969828930850008946621893775866,69782848969828930850008946621893775867⟩,⟨383805669334059119675049206420415767263,383805669334059119675049206420415767269⟩,⟨154289879072291766109369780981007138439,154359661921261595040219789927629032218⟩,⟨139565697939657861700017893243787551732,139565697939657861700017893243787551734⟩⟩
def K : DyadicBox := ⟨410765011890923347413878339976963981024,410803216792578996174199035465705996713⟩
def obs : Array DyadicBox := #[⟨9474778485012341739824449423092572002,9477382432294284192469047643054158711⟩,⟨7057904208075645390105535197296504161,7059369326516570376461843269818019105⟩,⟨3868834597355677630870808319300253944,3869614390113235569117601833319171305⟩,⟨1532789830774375732207102568948347286,1533180318258976728867107015066663299⟩,⟨431584813471204509102657965133026894,431709872353564564284009328039309597⟩,⟨85296396674195962725299287990283418,85322672785316793759899310725526515⟩,⟨11741424874955365112720012188339956,11745085769029683806430127920048918⟩,⟨1121159484923778184442928621887096,1121499801501163483765859006765206⟩,⟨74142414447529118304331756417949,74163628604797115622287212916435⟩,⟨3395223930986821228476502068000,3396114996397728775360393385668⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P110


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P111
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨5,by decide⟩,⟨5,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨79941392475383993073875880648084237174,79941392475383993073875880648084237175⟩,⟨439677658614611961906317343564463304457,439677658614611961906317343564463304463⟩,⟨176750418763074008686339572112914248391,176830360155549392679413447993562332632⟩,⟨159882784950767986147751761296168474348,159882784950767986147751761296168474350⟩⟩
def K : DyadicBox := ⟨424167211698120889807755924712850262070,424218986097534204316525317955678536000⟩
def obs : Array DyadicBox := #[⟨9190429015365765915983306687440279271,9193957018508903480673591839162901804⟩,⟨7019593769971464141009483120820631574,7021549738123815021304703608537884403⟩,⟨4002471410606066468462665334031737901,4003240608566235376109284697465854285⟩,⟨1652697142729844233998505147016892119,1653101945421429585145965688013083138⟩,⟨482257893035296243185828547825016308,482395293858780494834765843904385284⟩,⟨97946140874499845547779853079695961,97976183936849224396275514527130787⟩,⟨13739741749875996958396937487451340,13744013916430879445053998573437427⟩,⟨1327396722551123892980176350083780,1327794983060497109742381006807324⟩,⟨88309638512489636527998934522787,88334173681767799288151724409405⟩,⟨4051330051531906508274742706305,4052337084025350195857935482607⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P111
