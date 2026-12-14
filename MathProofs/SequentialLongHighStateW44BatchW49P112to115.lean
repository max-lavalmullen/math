import MathProofs.SequentialLongHighStateW44Literals


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P112
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨5,by decide⟩,⟨6,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨69151386536702561016134003426073059742,69151386536702561016134003426073059743⟩,⟨380332625951864085588737018843401828581,380332625951864085588737018843401828587⟩,⟨152893715632649362406672281575047535089,152962867019186064967688415578473608152⟩,⟨138302773073405122032268006852146119484,138302773073405122032268006852146119486⟩⟩
def K : DyadicBox := ⟨410005006351217578841577585329727532199,410042453506405348334935190603525367484⟩
def obs : Array DyadicBox := #[⟨9478726344890940470894908647104327058,9481274869347372936257001887457095809⟩,⟨7051355512446586369887660642245833367,7052792997232331784512253757833037889⟩,⟨3856786985052677579538537428878661510,3857565122556743622126705399743296127⟩,⟨1524352719511999819780273950881948505,1524741283578754129301919560211111182⟩,⟨428283049777502475664539028196617303,428407178557138329390456212631584601⟩,⟨84499114418292147099569731237130602,84525147292674993327146578150672570⟩,⟨11617435676580381066763003966559730,11621059195432598332034348430473501⟩,⟨1108447900765033817510596601970789,1108784716731679846142609309952708⟩,⟨73270396531572692079059384276908,73291407466978893914048654061586⟩,⟨3354767365673110380625133646203,3355651100690761280010513590801⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P112


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P113
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨5,by decide⟩,⟨6,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨80572854908510362907750823843904953298,80572854908510362907750823843904953299⟩,⟨443150701996806995992629531141477243139,443150701996806995992629531141477243145⟩,⟨178146582202716412389037071518873851741,178227155057624922751944822342717756698⟩,⟨161145709817020725815501647687809906596,161145709817020725815501647687809906598⟩⟩
def K : DyadicBox := ⟨425075725412031250420222992736745843907,425128433685067280512212096030051153495⟩
def obs : Array DyadicBox := #[⟨9159981346061482696449822144524010040,9163567695382189598138921612024148008⟩,⟨7008787870070822809857949629706669889,7010775474290727076617207416568512040⟩,⟨4007139612946849717740181859153266549,4007907301715799971779929559040562437⟩,⟨1659141486802922041292876523249429474,1659546107464230768119074742398926574⟩,⟨485235808160835976713411772621287689,485373814699509866746257329094304717⟩,⟨98716347311325772486904316258728077,98746617457321054264456496839916922⟩,⟨13863457455656554539623488057956539,13867768597991269741643846427818405⟩,⟨1340260581253866470917025785468295,1340662574825027583563927378182485⟩,⟨89195191932153217394546566403158,89219938214610731354835129381800⟩,⟨4092297773346447344005176556147,4093311944966834920216314481575⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P113


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P114
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨5,by decide⟩,⟨7,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨68653774913963858070783649408319706377,68653774913963858070783649408319706378⟩,⟨377595762026801219389310071745758385073,377595762026801219389310071745758385079⟩,⟨151793496334774090194502648841794870799,151862150109688054052573432491203190509⟩,⟨137307549827927716141567298816639412754,137307549827927716141567298816639412756⟩⟩
def K : DyadicBox := ⟨409411945205828935478408537268590892111,409448801948872227324331821584613219770⟩
def obs : Array DyadicBox := #[⟨9480636289046840456984170405319244972,9483141389035284710741060299977097086⟩,⟨7045421819297648999951418439334542672,7046837882994944481796753777810850233⟩,⟨3846977068858160637357065223196279198,3847753652332842521157232902936482845⟩,⟨1517624722668784043176559184214840227,1518011689977575624794245523211538650⟩,⟨425670116965514430056947137417102818,425793499345843225643097054565032392⟩,⟨83870319984531993060638331333574580,83896160258744546060613640292019303⟩,⟨11519804954270871904274210402609017,11523399039321844199920168495446049⟩,⟨1098445038304976313830946172147042,1098779101280978157554554706361562⟩,⟨72584253721497822715932211764660,72605104643810664273818182057298⟩,⟨3322926399136848521651226140102,3323804342966441874616004622552⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P114


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P115
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨5,by decide⟩,⟨7,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨81070466531249065853101177861658306663,81070466531249065853101177861658306664⟩,⟨445887565921869862192056478239120686646,445887565921869862192056478239120686652⟩,⟨179246801500591684601206704252126516031,179327871967122933667059805429988174341⟩,⟨162140933062498131706202355723316613326,162140933062498131706202355723316613328⟩⟩
def K : DyadicBox := ⟨425798082495796560002866397577796670040,425851534544753663831605443613668911791⟩
def obs : Array DyadicBox := #[⟨9135020085581138046593525305540971087,9138652392102219621710059582131792106⟩,⟨6999622964730000845197186372171199305,7001635516863082577981048401241449912⟩,⟨4010527307391344056642984301795022140,4011293716416998784942089984363069378⟩,⟨1664134280125457125038982376733262355,1664538666829555905653832573412284001⟩,⟨487566545702190702970224780987566603,487705016417742229399651145965146178⟩,⟨99321522918491817410101406661466455,99351971573586367868493531628901931⟩,⟨13960847381437438473273366632682126,13965189343653600683209077493357192⟩,⟨1350396202555428310156402075344971,1350801150845133913169365951167163⟩,⟨89893156587460366455691194893737,89918069726301846627541700476938⟩,⟨4124586276360908735914717302423,4125606072165942386628681223055⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P115
