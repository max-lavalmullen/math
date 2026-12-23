import MathProofs.SequentialLongHighStateW44Literals


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P296
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨14,by decide⟩,⟨8,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨190803319832954963409442444618906019478,190803319832954963409442444618906019479⟩,⟨1049418259081252298751933445403983107129,1049418259081252298751933445403983107135⟩,⟨421866140150663424098277245052401209065,422056943470496379061686687497020115088⟩,⟨381606639665909926818884889237812038956,381606639665909926818884889237812038958⟩⟩
def K : DyadicBox := ⟨799288274090616228373171189110824125283,799844222309265498250713685254651225488⟩
def obs : Array DyadicBox := #[⟨491945054700523557480622521255199674,493938373582773657575076492210039066⟩,⟨921677630190341373275560084410091480,924390815541725741375431532853997050⟩,⟨1253566758908243408347642214416883888,1255966026090275197184816166366565356⟩,⟨990278899738197653101707044060166724,991302591388156299379220404065423968⟩,⟨450607450801975436260936278906800187,450772929343184623029857954692676150⟩,⟨124678580525541979579037686864944833,124691345465126350155035915984710927⟩,⟨22303253505551747229857212585328692,22311573851234893229125646218404795⟩,⟨2637483212432615936261268398062372,2638789641365868316627993920729187⟩,⟨203523561415720630240890508686615,203617737917862956014646783559199⟩,⟨10169174186070251586104145487896,10172683167909230973667433681535⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P296


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P297
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨14,by decide⟩,⟨8,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨203924225795333654208072100001945105810,203924225795333654208072100001945105811⟩,⟨1121583241874335098144396550010698081955,1121583241874335098144396550010698081961⟩,⟨450876463233482709454047413104300628945,451080387459278043108255485204302574055⟩,⟨407848451590667308416144200003890211620,407848451590667308416144200003890211622⟩⟩
def K : DyadicBox := ⟨891628249384212553643947231321033176236,892336687621609664702409071544530573567⟩
def obs : Array DyadicBox := #[⟨247561211202382963842838816320929994,248750761948460424547361820579536889⟩,⟨548845807129984547698834275555544808,550844122777582080671916723849925033⟩,⟨874543569099817425534916628248450227,876738978810351426053005904933605704⟩,⟨790429309472151614808371530973078504,791588417736403769211072543182969306⟩,⟨394028556036476309881460120436668882,394278673939856959487518178474682306⟩,⟨114087886333052429267650838474169621,114101663428214443657301279715739543⟩,⟨20898553996701495356059406850075509,20905097897978040553054830055412702⟩,⟨2545481816223982072507604039674636,2546788896212676970815528604476431⟩,⟨204055861300782309692474458359631,204162722943160774332442282484915⟩,⟨10529824532941174815330599584406,10534060108966975628958101299457⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P297


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P298
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨14,by decide⟩,⟨9,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨190604889806392706826839897957770154672,190604889806392706826839897957770154673⟩,⟨1048326893935159887547619438767735850696,1048326893935159887547619438767735850702⟩,⟨421427411361934274794143014384629811979,421618016251740667500969854282587582137⟩,⟨381209779612785413653679795915540309344,381209779612785413653679795915540309346⟩⟩
def K : DyadicBox := ⟨798012356567585992005040718001961408304,798566263021762978238306365978519420988⟩
def obs : Array DyadicBox := #[⟨496785362190522504627781669858037809,498792828249316774554943254760508171⟩,⟨928382861622228033329424977677220000,931106604827045284279051920027964756⟩,⟨1259759138421249878503165162615796047,1262159909512715134168540742332501678⟩,⟨993311236838725509121114346256861458,994332316478628755824859028841156851⟩,⟨451440505036153496287086648225447277,451604704324073397203837466248963667⟩,⟨124832329135159448949621586847684414,124845191889473842026057081494377660⟩,⟨22321935457317269051351961289910164,22330276666917868169403313255495929⟩,⟨2638387725345007611306482675726051,2639693498178730026402343542037482⟩,⟨203479819165549817659174771778830,203573796301003826939448856955237⟩,⟨10162594874017110346519387346823,10166093939732467462471767774813⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P298


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P299
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨14,by decide⟩,⟨9,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨204122655821895910790674646663080970616,204122655821895910790674646663080970617⟩,⟨1122674607020427509348710556646945338388,1122674607020427509348710556646945338394⟩,⟨451315192022211858758181643772072026031,451519314678033754668972318418735107006⟩,⟨408245311643791821581349293326161941232,408245311643791821581349293326161941234⟩⟩
def K : DyadicBox := ⟨893153499505135612788442992011447400319,893864531904199644986694346803215623013⟩
def obs : Array DyadicBox := #[⟨244858646084978335324414772014343155,246038088467643711695964316389988081⟩,⟨544231317452161890844064523041349260,546218905904321274250560764560383110⟩,⟨869322471811876667579489553190328637,871513308488583851207959109434922686⟩,⟨787440369158247578601911974076819909,788600871386755101684788630383261861⟩,⟨393153132553455928638917298773863586,393404511284344512619028574641974460⟩,⟨113923375442721438306326896135326208,113937280187240920399487654224236045⟩,⟨20875302526795325893998766482263784,20881813899501667936098245743122687⟩,⟨2543632889538558474672266211210855,2544939261041185204290009936848512⟩,⟨204026718485803890485990117209770,204133757726831350974271033304754⟩,⟨10534041437144279601389183310701,10538289050417520295813471160414⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P299
