import MathProofs.SequentialLongHighStateW44Literals


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P152
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨7,by decide⟩,⟨6,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨96373975890377638093203972020614516658,96373975890377638093203972020614516659⟩,⟨530056867397077009512621846113379841619,530056867397077009512621846113379841625⟩,⟨213082860693624957824073982137578696330,213179234669515335462167186109599310850⟩,⟨192747951780755276186407944041229033316,192747951780755276186407944041229033318⟩⟩
def K : DyadicBox := ⟨450918828222353481398658788934116346033,450998823526859966209293037730811826325⟩
def obs : Array DyadicBox := #[⟨8012369004168129790400185384776321895,8017340749113651002042420471150052749⟩,⟨6470617167399595800804211073310656730,6473381825009569940293334755656189620⟩,⟨3995941689373113673155076117745023358,3996713371421437753582368256003733830⟩,⟨1779229685611817786747333684870309090,1779587732481636294140808520109122606⟩,⟨551154389553751933205747575364491435,551301514279376125205366792792010565⟩,⟨116875314013756634768975289324042661,116911100953245721141536310206418795⟩,⟨16873897563927099700915039651934972,16879241739875952117788808312952011⟩,⟨1658467528973354426282300027675641,1658969867107053673198634756896758⟩,⟨111259439079109643765375074581453,111289753782773137857822575336193⟩,⟨5114555887559247100595766065958,5115750486134253691829181913850⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P152


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P153
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨7,by decide⟩,⟨6,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨107795444262185439984820792438446410214,107795444262185439984820792438446410215⟩,⟨592874943442019919916514358411455256177,592874943442019919916514358411455256183⟩,⟨238335727263692007806438772081405012983,238443522707954193246423592873843459396⟩,⟨215590888524370879969641584876892820428,215590888524370879969641584876892820430⟩⟩
def K : DyadicBox := ⟨473670452872314695465074493103431470701,473775584491562433716999350028701875849⟩
def obs : Array DyadicBox := #[⟨6862259106395304045760195102978550192,6868002983747388317534306499376435234⟩,⟨5836143228577965217414357214980570647,5839405858546772213185959265833138440⟩,⟨3850437958766196236995980915423750268,3851313870009663346950558312196517569⟩,⟨1813470799415055400047543399308609278,1813746147308508294708927590718783495⟩,⟨585824635718970932318312291451928340,585970735020793258230241948951498805⟩,⟨128017883856039577626399780055771335,128057386507375747726888113770314290⟩,⟨18865850251685920826784946435886846,18872013877071714676084375619576131⟩,⟨1877971829671987619997535612470569,1878556478004519046371297350911555⟩,⟨126809917507182396905497333053138,126844726632549981149096061095774⟩,⟨5841413010708934306135805563059,5842746306645645631408777783485⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P153


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P154
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨7,by decide⟩,⟨7,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨95876364267638935147853618002861163294,95876364267638935147853618002861163295⟩,⟨527320003472014143313194899015736398117,527320003472014143313194899015736398123⟩,⟨211982641395749685611904349404326032042,212078517760017324547052203022328893209⟩,⟨191752728535277870295707236005722326588,191752728535277870295707236005722326590⟩⟩
def K : DyadicBox := ⟨450009153421145429510804128437137923900,450088164981476949420062724859565155217⟩
def obs : Array DyadicBox := #[⟨8057865764909463293577206052185981428,8062798064641019205045805199270464189⟩,⟨6494383057032107607367925157219203779,6497124346448573260858868593727328835⟩,⟨3999836644977002453069897921936288169,4000606510425284032564935601061487431⟩,⟨1776704687595866937376469247703295367,1777065424292031565584137084719265954⟩,⟨549368789884188756468202246856597235,549515806555739619546681263228225476⟩,⟨116345268608894068043236045837647021,116380886676154083914038143104725853⟩,⟨16782754274175079525615657265649244,16788064077535068058936486027134908⟩,⟨1648642458025526291477177407061397,1649141409100780700910293034306928⟩,⟨110571604165338793988786399993108,110601733390190505629755090148508⟩,⟨5082580598866611156366834255911,5083769381443992658001626700178⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P154


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P155
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨7,by decide⟩,⟨7,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨108293055884924142930171146456199763579,108293055884924142930171146456199763580⟩,⟨595611807367082786115941305509098699684,595611807367082786115941305509098699690⟩,⟨239435946561567280018608404814657677273,239544239617452204161538575961113877040⟩,⟨216586111769848285860342292912399527158,216586111769848285860342292912399527160⟩⟩
def K : DyadicBox := ⟨474746819049940375219122334319321156763,474853164759433895088312655465469548771⟩
def obs : Array DyadicBox := #[⟨6808735973344042663210536787188948138,6814506650042512857398960167969612702⟩,⟨5805274262759454546715360575830242091,5808556596248458614285241603126794309⟩,⟨3841812415168882351884459855562245134,3842695587895193367766314854259055818⟩,⟨1813914789886294360587773225232184836,1814185647775019753378195847294729304⟩,⟨587040239797111142226770443959131037,587186130324791418824815725791522431⟩,⟨128453553601161157807496601214022262,128493208229875913137316996664456424⟩,⟨18947613161438823626878208631816819,18953813642842592604633023750528473⟩,⟨1887226336460062274630337306704565,1887814777244357994585459479851132⟩,⟨127475111945735102227524765489105,127510128476145045059136295786831⟩,⟨5872722914823407058783604776227,5874062543568402661450948443681⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P155
