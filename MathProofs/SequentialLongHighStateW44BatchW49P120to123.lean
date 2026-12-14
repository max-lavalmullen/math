import MathProofs.SequentialLongHighStateW44Literals


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P120
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨6,by decide⟩,⟨0,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨87952602884573366673045373911450731848,87952602884573366673045373911450731849⟩,⟨483739315865153516701749556512979025164,483739315865153516701749556512979025170⟩,⟨194463204977791713714103321718217568115,194551157580676287080776367092129018851⟩,⟨175905205769146733346090747822901463696,175905205769146733346090747822901463698⟩⟩
def K : DyadicBox := ⟨436382927266153449523687408402882403560,436447404334166638756083719047181149252⟩
def obs : Array DyadicBox := #[⟨8708440588204922855394317939344369295,8712700010360415192346772153276109539⟩,⟨6817370367697141103014691162869030445,6819727199713155503750205931466529374⟩,⟨4031708298258926674060426144372560557,4032465628217569513371734537572763414⟩,⟨1725287220487506183222185097173458803,1725680138989972162455022442986483403⟩,⟨518236107699024764019544191933334318,518379818589878593044548197939878377⟩,⟨107501314351672964012693814334005597,107534198058547621508516860116543656⟩,⟨15294652983785238057265123255187385,15299431900318963503673752668514216⟩,⟨1490126419506404705775432155142237,1490573511120195735797834123656415⟩,⟨99540970114447905389522595440398,99568241544057934537531175457853⟩,⟨4571011894387719889722252706629,4572109580110164870845810691023⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P120


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P121
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨6,by decide⟩,⟨0,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨88994227914314634327909421953068738108,88994227914314634327909421953068738109⟩,⟨489468253528730488803501820741878059594,489468253528730488803501820741878059600⟩,⟨196766237918549656499007731938234979956,196855232146463971133335641360188048698⟩,⟨177988455828629268655818843906137476216,177988455828629268655818843906137476218⟩⟩
def K : DyadicBox := ⟨438084050067035564888136151084419730610,438150320837724384604118423935492908647⟩
def obs : Array DyadicBox := #[⟨8631737991455476944590910195865995936,8636089810333133190896101942996401970⟩,⟨6781337487241864877590651848595107014,6783745903949715905952497987234000329⟩,⟨4030856625423379517914777152855769339,4031613612308367476930950520768442561⟩,⟨1733230194749106605629079770319888340,1733620037201534843758527329961688233⟩,⟨522602010909996188362762950321482501,522746323966750221753675331954008590⟩,⟨108703270489133837905873754494569075,108736517908869389417883412303411017⟩,⟨15493723291273532738438372243730303,15498570233384431560439148319709720⟩,⟨1511149608369256964869301647760947,1511603302489204577053617625454818⟩,⟨100997701088688366842506408667765,101025338676166049248359432695935⟩,⟨4638470067962034770249702099301,4639579604071943704796930661244⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P121


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P122
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨6,by decide⟩,⟨1,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨86923185227892409699466006398971741010,86923185227892409699466006398971741011⟩,⟨478077518753408253347063035194344575555,478077518753408253347063035194344575561⟩,⟨192187162538870117845519340148126519373,192274085724098010255218806154525491117⟩,⟨173846370455784819398932012797943482020,173846370455784819398932012797943482022⟩⟩
def K : DyadicBox := ⟨434727794873553999983140187354022581068,434790532496866570370059614847659651564⟩
def obs : Array DyadicBox := #[⟨8781307241612065464501746193205796947,8785474493153070508196016518792218098⟩,⟨6850903405408707139860351424622675548,6853209051195482795096443271413597672⟩,⟨4031522932775302416345019250558196145,4032281056111746789483885446018423156⟩,⟨1717093031417696280461704563531894293,1717488643988511576747970739963191530⟩,⟨513846148043900869625551747732961049,513989214519622547330192982743061601⟩,⟨106303186327744750812707794810852164,106335709403297709383591034223893123⟩,⟨15097071372833601912016276590682067,15101783571443634224771696953265438⟩,⟨1469308034008387461898077592429939,1469748661027808646984018093268618⟩,⟨98099957668497335753764154172376,98126869791345376707012229970454⟩,⟨4504301406626666736979774991369,4505387404860068310198859374735⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P122


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P123
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨6,by decide⟩,⟨1,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨90023645570995591301488789465547728947,90023645570995591301488789465547728948⟩,⟨495130050640475752158188342060512509208,495130050640475752158188342060512509214⟩,⟨199042280357471252367591713508326028701,199132304003042247958893202297791576434⟩,⟨180047291141991182602977578931095457894,180047291141991182602977578931095457896⟩⟩
def K : DyadicBox := ⟨439791543484920488831035302131869653033,439859620692145969387138480528328390185⟩
def obs : Array DyadicBox := #[⟨8553105036512756975186174082027417608,8557547202735457237637190057978387632⟩,⟨6743706333513534769787919765127961498,6746165487330965991284868381510741768⟩,⟨4028999204757191564420228093895401175,4029756894131680719696962828522922378⟩,⟨1740733023376342112208610445550810320,1741119480532519171999273145466236256⟩,⟨526839421148778538377453006376068880,526984279908726917655049614827504674⟩,⟨109880380104105648536801297320803853,109913985790261756667678184905478224⟩,⟨15689552968103510431418578570427070,15694467656411655634164288779706362⟩,⟨1531880073089537191142292816023587,1532340354113177716299097867125950⟩,⟨102435778630262942070534895266367,102463780737160602678532846646864⟩,⟨4705087669450790458796997693236,4706208945510499132875425652641⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P123
