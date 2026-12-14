import MathProofs.SequentialLongHighStateW44Literals


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P084
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨4,by decide⟩,⟨2,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨58707514197751939825071003503991584284,58707514197751939825071003503991584285⟩,⟨322891328087635669037890519271953713562,322891328087635669037890519271953713568⟩,⟨129802313891229538953231988747325392851,129861021405427290893057059750829384439⟩,⟨117415028395503879650142007007983168568,117415028395503879650142007007983168570⟩⟩
def K : DyadicBox := ⟨398609234241961966336087735690188241994,398635473834503316100611014730853586525⟩
def obs : Array DyadicBox := #[⟨9287494534919617126541093520906268149,9289190692504171223309203200331714920⟩,⟨6778916193301842523252041097213986657,6779951480077350091852759003790455648⟩,⟨3591385139461827291720645950060573271,3592089033848892514588925143200074490⟩,⟨1368717468038937997879219298769816498,1369058660758551539140600976882343305⟩,⟨371612553863594732668608265714930041,371718589170518980250958769980809615⟩,⟨71267555758993749444977692762141586,71289347837654790890250470469214517⟩,⟨9592133226458946149150907366428629,9595136261278805951146552573557885⟩,⟨902110969326539718766801989892504,902390466022828675254208134569661⟩,⟨59124673854317529704583802796119,59142321754208112010215897116326⟩,⟨2696691744894649209410527082993,2697450252143206441551637350969⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P084


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P085
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨4,by decide⟩,⟨2,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨63794137893785907021743855171444971839,63794137893785907021743855171444971840⟩,⟨350867758415822488619591203442947345114,350867758415822488619591203442947345120⟩,⟨141048838883160640425075663784064832735,141112633021054426332097407639236277711⟩,⟨127588275787571814043487710342889943678,127588275787571814043487710342889943680⟩⟩
def K : DyadicBox := ⟨403886960734944454980236268650860228798,403918354710095556501564332476461226360⟩
def obs : Array DyadicBox := #[⟨9442262869413415406480428033493765444,9444357308138781245305261908813841567⟩,⟨6950917688077395700491059088567553354,6952136270283900584209029695967108307⟩,⟨3736372176765465958526156345612808472,3737122598896670119013832139886455139⟩,⟨1448279810334618435285379061476744763,1448647568699763399613429329216510961⟩,⟨399671376813310544377500835495587561,399786851981684378631403108594411141⟩,⟨77714414265832342149183000377779293,77738326811339038101458221937274432⟩,⟨10571237875107602764902429673139208,10574544540405491243364243153332600⟩,⟨1001550188323018554539292472538173,1001857548833661316719702501875707⟩,⟨65939860008073023837535727198332,65959150577729233980515666980253⟩,⟨3014190902209380589937694841371,3015011485421756399367636155240⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P085


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P086
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨4,by decide⟩,⟨3,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨57774045393656300775875941672158073512,57774045393656300775875941672158073513⟩,⟨317757249665109654267317679196869404316,317757249665109654267317679196869404322⟩,⟨127738414365374081015461707037141500534,127796188410767737316237582978813658611⟩,⟨115548090787312601551751883344316147024,115548090787312601551751883344316147026⟩⟩
def K : DyadicBox := ⟨397695384836431839675490804108235709637,397720738341298905008908281429832541956⟩
def obs : Array DyadicBox := #[⟨9246032560256085129920584229701548572,9247659684245109675063422023966387828⟩,⟨6739053771612559861154133838682613902,6740057640276313119999490045367276671⟩,⟨3561491951839550094148737354198937689,3562185459841163756959515036788645224⟩,⟨1353350088899356610805749015261400599,1353685765092283683318278213375252099⟩,⟨366377941836975021293046577457210634,366482122610874600169484182282584139⟩,⟨70086709120910483067316461142100019,70108099662070028946230245336638014⟩,⟨9414438704570800044970021508195874,9417385401613114965799667223991619⟩,⟨884132359477368779299556052915174,884406720759320728033430691463488⟩,⟨57893039159737035346819103859338,57910382841672849935393834107717⟩,⟨2639220823087275136446515227758,2639967652671354209014798047782⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P086


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P087
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨4,by decide⟩,⟨3,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨64727606697881546070938917003278482611,64727606697881546070938917003278482612⟩,⟨356001836838348503390164043518031654360,356001836838348503390164043518031654366⟩,⟨143112738409016098362845945494248725052,143177466015713979908916884411252003538⟩,⟨129455213395763092141877834006556965222,129455213395763092141877834006556965224⟩⟩
def K : DyadicBox := ⟨404911090264396839312523577164393450289,404943491696074110710940402367308976103⟩
def obs : Array DyadicBox := #[⟨9457792399650769758689021654505867456,9459963651977594671731136453338132736⟩,⟨6974287248653800041174161354332532214,6975541776519424505789331321518662161⟩,⟨3759716897261058151700813707789670832,3760473827021704417787655118199760266⟩,⟨1462109124390098328827434058668248236,1462481065586619603615848345860678768⟩,⟨404730108896857688709663846261744819,404847189117436959005940789983034712⟩,⟨78898160354984034549090217207459154,78922450181594876162517458235511003⟩,⟨10752620524328507514464069226041279,10755982483789813552652200672655626⟩,⟨1020037125970987421841879826637684,1020349598033112041042297102216408⟩,⟨67207310532761562393973138033996,67226900908296295665734611152204⟩,⟨3073142568570020456561028469853,3073974296986770208553220488175⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P087
