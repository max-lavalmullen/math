import MathProofs.SequentialLongHighStateW44Literals


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P352
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨17,by decide⟩,⟨6,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨232486922658753023478553814993321801241,232486922658753023478553814993321801242⟩,⟨1278678074623141629132045982463269906825,1278678074623141629132045982463269906831⟩,⟨514028585998502934911082484950234502543,514261072921161687934561038765227824348⟩,⟨464973845317506046957107629986643602482,464973845317506046957107629986643602484⟩⟩
def K : DyadicBox := ⟨1159999918718003755699934572362006171513,1161198002668399295097914734053612016763⟩
def obs : Array DyadicBox := #[⟨42750294511284572937952275146356869,43031894726859230014338525239531509⟩,⟨134497338508940685814902589547546133,135223020277329718070294952277805819⟩,⟨306606942854860341956849783898450794,307877717212876818322151881332675466⟩,⟨396090867574121707877471802452134362,397194981704704655162081465355302157⟩,⟨263763312055922285310985374921043485,264164222348350405210953375016060508⟩,⟨89971562316250321080827822328553809,90023017567773690000910067100906901⟩,⟨17415899445832930256054206887771183,17417762925114733451517116300122624⟩,⟨2187148516486953311818934232878099,2188107894605787850180044793340480⟩,⟨188199950952842394073090661537124,188319879385026405891200699457019⟩,⟨10643286489327401817315015206988,10649444332395752084680531168988⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P352


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P353
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨17,by decide⟩,⟨6,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨243908391030560825370170635411153694797,243908391030560825370170635411153694798⟩,⟨1341496150668084539535938494761345321383,1341496150668084539535938494761345321389⟩,⟨539281452568569984893447274894060819196,539525360959600545718817445529471972894⟩,⟨487816782061121650740341270822307389594,487816782061121650740341270822307389596⟩⟩
def K : DyadicBox := ⟨1301187203672263800312188817880599213886,1302666475784762363710102324084196231533⟩
def obs : Array DyadicBox := #[⟨19250644327197279684310883720979004,19392015427227406954230619521096004⟩,⟨68869637963062379955925895514702171,69293861127016018524300356753262561⟩,⟨180356891998900877397465464967544402,181240973053727983351285029392491003⟩,⟨272621069366196202660580888289906544,273565970703644126198905510430364469⟩,⟨211101029010138218828206559669850263,211527975048922201733873066505461234⟩,⟨79940795468487159913524607645158063,80010503163443720675031101140160137⟩,⟨16107048665040002438535546489898320,16109835508020779881420895692569686⟩,⟨2025741901545391512878706761928434,2026446369645823229969487383750096⟩,⟨176306069893863451454627822136921,176419952551140488675893678380623⟩,⟨10357013730501465011163110474007,10363865162378375347094265567760⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P353


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P354
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨17,by decide⟩,⟨7,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨231989311036014320533203460975568447876,231989311036014320533203460975568447877⟩,⟨1275941210698078762932619035365626463318,1275941210698078762932619035365626463324⟩,⟨512928366700627662698912852216981838253,513160356011663677019446055677957406705⟩,⟨463978622072028641066406921951136895752,463978622072028641066406921951136895754⟩⟩
def K : DyadicBox := ⟨1154354169796308255392423267196169789863,1155541321721925515081965998719359949262⟩
def obs : Array DyadicBox := #[⟨44209192549370086436623783569232393,44498968801945706823178187693318489⟩,⟨138287842780032905264939791111593970,139029460506269039057299639241652222⟩,⟨313311866540480225246283484922403823,314600446676909134714634886471362256⟩,⟨402030104597526254375664062543287405,403139652291324606800120665450826202⟩,⟨266075546807695174641178238201034260,266474715273708395424785755894607471⟩,⟨90400188505239396461554211437554311,90450839785444737487326672512823804⟩,⟨17474846357332902332438622026539695,17476706682828629171831717338887198⟩,⟨2194261542134197452894529998598837,2195230891600461197807100147933694⟩,⟨188661833128223302669662760343903,188781847811734201354508804262790⟩,⟨10651073772987917486955200902383,10657198120483203215097947708439⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P354


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P355
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨17,by decide⟩,⟨7,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨244406002653299528315520989428907048161,244406002653299528315520989428907048162⟩,⟨1344233014593147405735365441858988764885,1344233014593147405735365441858988764891⟩,⟨540381671866445257105616907627313483483,540626077869098556633932428616742390535⟩,⟨488812005306599056631041978857814096322,488812005306599056631041978857814096324⟩⟩
def K : DyadicBox := ⟨1307878537781479067175097443585825031094,1309371493617333363709633709951948016093⟩
def obs : Array DyadicBox := #[⟨18570940571861972201948966505276807,18707942064206644325174915812980498⟩,⟨66799949115624061488211584535991477,67213687024132853103281856280793334⟩,⟨175973004987421481268226963592048732,176841581539373988385981188593725419⟩,⟨267834642339591665659599795937310033,268771360104412233061299887550066068⟩,⟨208842294699094507527721761078789545,209269705699462505231391250604601999⟩,⟨79493468392919932163428308043182638,79563952365377287005335796639190349⟩,⟨16051869131266250858898682969376737,16054732435350409876487559881193615⟩,⟨2018910031732625732365779526121235,2019602485511440302242859162020219⟩,⟨175742542797661999243312705061919,175855981656098678184818922689700⟩,⟨10339824569689788624178063439707,10346701529559699574692021833980⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P355
