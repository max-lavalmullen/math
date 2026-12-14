import MathProofs.SequentialLongHighStateW44Literals


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P240
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨12,by decide⟩,⟨0,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨169620370945598597904255279695075102597,169620370945598597904255279695075102598⟩,⟨932912040200792288473404038322913064283,932912040200792288473404038322913064289⟩,⟨375030640160718499966308423405811051841,375200260531664098564212678685506126947⟩,⟨339240741891197195808510559390150205194,339240741891197195808510559390150205196⟩⟩
def K : DyadicBox := ⟨680316111096693874583607766786425464159,680690044406691589595382923218206738707⟩
def obs : Array DyadicBox := #[⟨1266211963527874641234266718576988887,1269953136238622911406452455280458367⟩,⟨1822790989723366189744658982562109005,1826454569174258003377890935760597151⟩,⟨1966743330078891946616739303272247446,1969045251159620585788686378492697048⟩,⟨1306434620680684017799004375132724389,1307124116561171774597459868938707056⟩,⟨533416004371731749798175129847476019,533473343713658788270630851233678318⟩,⟨138853397205772842815987231599829974,138886151922952341354593137851136417⟩,⟨23662515161760847820732141917094025,23672034875463142622758938554772761⟩,⟨2647489677300326263649325019385753,2648653078845395602154757801727575⟩,⟨193667204231396485239861562791077,193740824652239230763740663791145⟩,⟨9319075016270967338515329810920,9321696202037521016970793012190⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P240


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P241
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨12,by decide⟩,⟨0,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨170661995975339865559119327736693108858,170661995975339865559119327736693108859⟩,⟨938640977864369260575156302551812098719,938640977864369260575156302551812098725⟩,⟨377333673101476442751212833625828463684,377504335097451782616771952953565156797⟩,⟨341323991950679731118238655473386217716,341323991950679731118238655473386217718⟩⟩
def K : DyadicBox := ⟨685425346617963055024452955784323252112,685806730778616840422298484027692338079⟩
def obs : Array DyadicBox := #[⟨1214354040245587997628929747643258918,1218002721238409106158369303947291839⟩,⟨1769905731578361673739481909185768669,1773533832629254549916984896564104797⟩,⟨1929955430107996350861428881505188837,1932273059757804550372585523069747779⟩,⟨1291501642844018243631849371423844343,1292209145533741275220300290850027888⟩,⟨529730117038494817281572238737185473,529790442530952862979663683829765206⟩,⟨138297628715593083791761323575791488,138329556824732352899044858335611287⟩,⟨23629916840780358458902351901935823,23639423393504042378784765044991215⟩,⟨2651032837007689526836819218994315,2652205745892766312278055438984721⟩,⟨194372324894138847159055268226998,194446887989368845473051021262633⟩,⟨9366886679682203446176893325338,9369544037198211912843195771360⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P241


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P242
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨12,by decide⟩,⟨1,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨168590953288917640930675912182596111759,168590953288917640930675912182596111760⟩,⟨927250243089047025118717517004278614674,927250243089047025118717517004278614680⟩,⟨372754597721796904097724441835720003099,372923188675085821738655117747902599214⟩,⟨337181906577835281861351824365192223518,337181906577835281861351824365192223520⟩⟩
def K : DyadicBox := ⟨675334564445033453550462248109139346288,675701266587467954936587350035505562415⟩
def obs : Array DyadicBox := #[⟨1319020463722018395865131480155840363,1322853046906569574550763522725095821⟩,⟨1875885071108118116659944933062170391,1879582324207122837583236719970145873⟩,⟨2003190039335774578305116055826009714,2005475524931559935808131099180358164⟩,⟨1321098918841260002496038591469318642,1321770570391543447931519476069908378⟩,⟨537006252463325938794253530938453902,537060663131894529172195586315794005⟩,⟨139384250893060481379838932570186282,139417795086338036970718818794809285⟩,⟨23690893562874091063612747174370599,23700422129584348750299655810803633⟩,⟨2643593993567196902867417734772364,2644747848637487762500298264190712⟩,⟨192950684352811231500747210621426,193023382607735722419575185000947⟩,⟨9271309204683624014692796757542,9273895326310669817011115129319⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P242


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P243
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨12,by decide⟩,⟨1,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨171691413632020822532698695249172099696,171691413632020822532698695249172099697⟩,⟨944302774976114523929842823870446548328,944302774976114523929842823870446548334⟩,⟨379609715540398038619796815195919512427,379781406954030059442329513891168684530⟩,⟨343382827264041645065397390498344199392,343382827264041645065397390498344199394⟩⟩
def K : DyadicBox := ⟨690543478421385848594644001638492644872,690932361005040981287752830792725826084⟩
def obs : Array DyadicBox := #[⟨1164644523289794488263439297100136649,1168201905686686608123508847824586552⟩,⟨1718477525614880627361764978573077821,1722069198190230386756184519203269453⟩,⟨1893700473925736854217892774917373373,1896032683870564076023307810980660692⟩,⟨1276654771857444534008968177872498041,1277380007040111980010479408475510991⟩,⟨526036964793547974073493990203086970,526100534421088161299356173023705650⟩,⟨137730516034738849987832374758361091,137761599961677212261781734161856739⟩,⟨23593896927002046726991253319310622,23603386229631213153275131395184505⟩,⟨2654137141228355255891194201231858,2655319282834912235577579705302042⟩,⟨195049145881756996404613638015004,195124649846441350784276220015941⟩,⟨9413611577715346770301795658644,9416305378317859269870492810413⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P243
