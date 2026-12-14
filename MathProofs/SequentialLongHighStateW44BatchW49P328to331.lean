import MathProofs.SequentialLongHighStateW44Literals


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P328
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨16,by decide⟩,⟨4,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨220257605128491517261744399146916459736,220257605128491517261744399146916459737⟩,⟨1211416828206703344939594195308040528548,1211416828206703344939594195308040528554⟩,⟨486989564939094744665716866513832292476,487209822544223236182978610912979208939⟩,⟨440515210256983034523488798293832919472,440515210256983034523488798293832919474⟩⟩
def K : DyadicBox := ⟨1032047081176790751632485954471712008204,1033003769785957596818248602024928545166⟩
def obs : Array DyadicBox := #[⟨94648801289645830351705216409862122,95198088141480734900361243174695911⟩,⟨257464863330230362791309370136543230,258652222656897177452200512294514876⟩,⟨503589672410570113357510593040319644,505298619759121648120683421590180351⟩,⟨553467742641593167881247507753580617,554660680390856398694082736610865985⟩,⟨320387350053204039469726586964342151,320734075124263054712721108075087185⟩,⟨100389942885826402962814194580778506,100421866143300120140810599440136014⟩,⟨18901958598642789049685454170960107,18905374211044504784773202978401942⟩,⟨2357574944488693176217789429824221,2358742642779714274868341731510812⟩,⟨197787503712185945452275037281150,197905759358774985931573041233910⟩,⟨10727284030754834106074739892005,10732594203144487766146690747784⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P328


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P329
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨16,by decide⟩,⟨4,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨228915119207147254509910082663017579385,228915119207147254509910082663017579386⟩,⟨1259033155639309899804505454646596686617,1259033155639309899804505454646596686623⟩,⟨506131328567002579721411192767931868020,506360243686209726975921102850594885603⟩,⟨457830238414294509019820165326035158770,457830238414294509019820165326035158772⟩⟩
def K : DyadicBox := ⟨1120339134556140307759067242138635829103,1121460956315140365699710428193813081733⟩
def obs : Array DyadicBox := #[⟨54270257136878100434373605440162004,54615160550454750813219075570035831⟩,⟨163771636624367639043738197528133963,164617100284238774136710669697094065⟩,⟨357133050760264013796345461903477886,358532380962047270640124104810568565⟩,⟨439664214104460027735840948641432322,440804075089344075315345168222088407⟩,⟨280359216956399083447131260186599848,280746656522743186494822815019454273⟩,⟨93037103792872847168881441559039721,93082790506719508360637406085675149⟩,⟨17842327280790573170744177801556992,17844322720889213472271383885939645⟩,⟨2238057368856999484562054357394318,2239085737355814208354004128840634⟩,⟨191389569718688883599215464809221,191509808086370238278553677262766⟩,⟨10690733302468476227656072913665,10696647509572623261857444120055⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P329


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P330
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨16,by decide⟩,⟨5,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨219507090415041854773893773891871788907,219507090415041854773893773891871788908⟩,⟨1207288997282730201256415756405294838988,1207288997282730201256415756405294838994⟩,⟨485330176907657540905079134074928525273,485549683998072582759853027848820397065⟩,⟨439014180830083709547787547783743577814,439014180830083709547787547783743577816⟩⟩
def K : DyadicBox := ⟨1024881759591835237079508406236381580049,1025825339682263020682796069122173136763⟩
def obs : Array DyadicBox := #[⟨99175671369797900223733040825486769,99746553547294763775974638866693281⟩,⟨267316020624826087265939026212119516,268536328420914745165423778394014470⟩,⟨517929528806424998862317956289930525,519664473915388641983867494925946539⟩,⟨563808554336711352732573075054883976,565003750978408009562911077665029754⟩,⟨323832918035777752735122119371521342,324175669024402624195017487421271654⟩,⟨101023934132911168875283961929412609,101054734912920002583643460284546454⟩,⟨18994944254003590118119060741200252,18998520461763207921003555265768006⟩,⟨2367493928537239768290257102714456,2368671662689404058938191102214840⟩,⟨198245994770147983297813055904354,198363917249548687133779175456242⟩,⟨10725478702563417693122888531918,10730736728277365006604669772660⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P330


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P331
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨16,by decide⟩,⟨5,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨229665633920596916997760707918062250214,229665633920596916997760707918062250215⟩,⟨1263160986563283043487683893549342376177,1263160986563283043487683893549342376183⟩,⟨507790716598439783482048925206835635223,508020382232360380399046685914753697476⟩,⟨459331267841193833995521415836124500428,459331267841193833995521415836124500430⟩⟩
def K : DyadicBox := ⟨1128508187279558739646671360452146213903,1129645614370827352896128943806262129852⟩
def obs : Array DyadicBox := #[⟨51639105299162856807783720725061032,51969792079444705851907469554726013⟩,⟨157211116836872824261810712857182688,158030369486496476226459830457242747⟩,⟨346049667063253548754153337180277564,347421875287888039003245046958677614⟩,⟨430330130463454714134425801572437304,431463118834065301723209501829054255⟩,⟨276873109781563342810178051578591224,277263561527674247776591919132580460⟩,⟨92394976022219560551052667044832870,92441873942177668542625470358297687⟩,⟨17752101768857010428625550412131997,17754042957140635173747242296349250⟩,⟨2227398301966093035063930586177123,2228412685329365578079665475632927⟩,⟨190744151621311633322958989819353,190864383641061024535663023518699⟩,⟨10682382782201774519799867594327,10688348725329281676227003523624⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P331
