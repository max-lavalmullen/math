import MathProofs.SequentialLongHighStateW44Literals


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P424
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨21,by decide⟩,⟨2,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨290099523703990094980165736557593968074,290099523703990094980165736557593968075⟩,⟨1595547380371945522390911551066766824407,1595547380371945522390911551066766824413⟩,⟨641410046909522100001146443528840263411,641700146433226090096126609265397857383⟩,⟨580199047407980189960331473115187936148,580199047407980189960331473115187936150⟩⟩
def K : DyadicBox := ⟨2190132157649506978718456449582019753714,2193655229325390739167313686794591825408⟩
def obs : Array DyadicBox := #[⟨459541278952503328925022697144930,464435833404276622445722257120116⟩,⟨2590338927353626220548875620311055,2614874810293032327976851493488107⟩,⟨11040495437619805613013689494291975,11131898321240842706016306958525410⟩,⟨30407201724910359741098300428439836,30615447161354005193614502710745037⟩,⟨47658533835031097817360843675207125,47898964272674073739140696072230568⟩,⟨35198471395987876159418432117680787,35304859665109124525274505167872278⟩,⟨10860804688408225668196188485320157,10875214974565198935634434451816971⟩,⟨1536114810818113639356857527976122,1536616931423163978221757525861918⟩,⟨127370823079477912679846122388484,127403707567621527120402456245302⟩,⟨7617022523112350501314293902161,7622645955542462518472835968282⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P424


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P425
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨21,by decide⟩,⟨2,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨295186147400024062176838588225047355630,295186147400024062176838588225047355631⟩,⟨1623523810700132341972612235237760455965,1623523810700132341972612235237760455971⟩,⟨652656571901453201472990118565579703297,652951758048853225535166957153804750657⟩,⟨590372294800048124353677176450094711260,590372294800048124353677176450094711262⟩⟩
def K : DyadicBox := ⟨2332186449986984327403218096477027761389,2336070856639882145898032004093276182324⟩
def obs : Array DyadicBox := #[⟨290528995523277481063115947779282,293737064924492886395552577625008⟩,⟨1713683021941632283216409083852630,1730575591193126697716744871341200⟩,⟨7652005294561310897794563612989996,7718339189931886122123516737783096⟩,⟨22319921786505522958475376319708765,22481896161802724258746590147131680⟩,⟨37745882482562219760677001324098132,37951981283962927831374550733268978⟩,⟨30504540986455802411390357559747955,30607445933663340286257750780572485⟩,⟨10169455997914184622160135683086479,10185128363848045659211873884417743⟩,⟨1494137615380540532781139625300284,1494773620750362490721715797671741⟩,⟨123816278322695973226191131639977,123839252059112607771707779124232⟩,⟨7290509686078256752298689582425,7295557251109256990572327153082⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P425


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P426
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨21,by decide⟩,⟨3,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨289166054899894455930970674725760457302,289166054899894455930970674725760457303⟩,⟨1590413301949419507620338710991682515161,1590413301949419507620338710991682515167⟩,⟨639346147383666642063376161818656371094,639635313438566536519307132493382131555⟩,⟨578332109799788911861941349451520914604,578332109799788911861941349451520914606⟩⟩
def K : DyadicBox := ⟨2165275642309140190600688586435958944087,2168736332265666597313163870936834859682⟩
def obs : Array DyadicBox := #[⟨499390133602083475024661005847074,504673581167778999217037353027327⟩,⟨2791410913112098868185952078768198,2817655306861837524735588136362906⟩,⟨11794817144432402865306634047791846,11891624563389879115594543804469858⟩,⟨32137315364154296019150815932243621,32355013640468763887554761371590161⟩,⟨49662968332038450428339661192690420,49909791346673616582783840403261327⟩,⟨36083750130010258605580377797362668,36190583644478399502920310127986050⟩,⟨10984004614715569282200955418110978,10998173165301104127559507543201698⟩,⟨1543820657633669649602637610547126,1544300183428981601335638693749332⟩,⟨128073068612639544315538240269468,128107808386770794005061205232364⟩,⟨7678944484692644851940013294740,7684668166195354242653217539332⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P426


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P427
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨21,by decide⟩,⟨3,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨296119616204119701226033650056880866402,296119616204119701226033650056880866403⟩,⟨1628657889122658356743185075312844765211,1628657889122658356743185075312844765217⟩,⟨654720471427308659410760400275763595614,655016591043512779111986433925820476484⟩,⟨592239232408239402452067300113761732804,592239232408239402452067300113761732806⟩⟩
def K : DyadicBox := ⟨2359518759380677497620588160391087990952,2363473605187390779798543897963030144615⟩
def obs : Array DyadicBox := #[⟨266819769792446082326228515510520,269785365170405318387633432971971⟩,⟨1586887806114469884317645360194864,1602643520722140851070784392853491⟩,⟨7145745354053681386214354036747181,7208204165228916127254103559160457⟩,⟨21059404644424771150889910390023584,21213817192256703656667582107960407⟩,⟨36106965701746434691138610458420340,36306912026849054464070216734554059⟩,⟨29670303037437662404956084484226561,29772380146660839025039534140396214⟩,⟨10038970173167995832935345625087023,10054861758252956186429358529744027⟩,⟨1486383816470209231908492099044245,1487045951728326272677236746414804⟩,⟨123212352694032020363456336103893,123233545864706965718086538612419⟩,⟨7232906643898662560433700588998,7237844243200115104226943393619⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P427
