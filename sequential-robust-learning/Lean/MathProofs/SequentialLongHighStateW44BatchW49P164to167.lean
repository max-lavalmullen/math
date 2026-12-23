import MathProofs.SequentialLongHighStateW44Literals


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P164
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨8,by decide⟩,⟨2,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨113152692905102093979210940693074498117,113152692905102093979210940693074498118⟩,⟨622339810978061516885660173811909739643,622339810978061516885660173811909739649⟩,⟨250180604013180729788035389872387715336,250293756706085831882014600813080789838⟩,⟨226305385810204187958421881386148996234,226305385810204187958421881386148996236⟩⟩
def K : DyadicBox := ⟨485654790353950672025313392478963601102,485773563598317106031377740294623890903⟩
def obs : Array DyadicBox := #[⟨6277844185171507984283324392958122448,6283841179974636413837662217392776356⟩,⟨5493391122232841637412079743193502046,5496855454546023095223693729530123866⟩,⟨3748524033668093638276101968284529857,3749493630813847799584954383684030011⟩,⟨1813619698115366661937353783226535993,1813844282469085031786930932114286852⟩,⟨597515613632395693620933986290443774,597658659948807466159043938551078284⟩,⟨132460621738294487448731865004305572,132501694718113178434025735747109842⟩,⟨19720198451313848949044892456234858,19726762448700412274871804429034692⟩,⟨1975973792001757777838955953855389,1976600210782414952561930232590069⟩,⟨133906005312470184338803196451345,133943106317868932470388198363506⟩,⟨6176649344277580632113834464438,6178052495317047921728469231791⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P164


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P165
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨8,by decide⟩,⟨2,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨118239316601136061175883792360527885672,118239316601136061175883792360527885673⟩,⟨650316241306248336467360857982903371196,650316241306248336467360857982903371202⟩,⟨261427129005111831259879064909127155220,261545368321712967321054948701487683109⟩,⟨236478633202272122351767584721055771344,236478633202272122351767584721055771346⟩⟩
def K : DyadicBox := ⟨497872239264388866053655125756466289890,498005195211848325913432901648332232912⟩
def obs : Array DyadicBox := #[⟨5713851239303530561513790616053860696,5720011299223991802161553830203972677⟩,⟨5150943559909961437886098948413089735,5154576424433604867989275894503757865⟩,⟨3634547130471505901946333201346352000,3635620181870134068227081922883939293⟩,⟨1804365829557556551415904683264857250,1804552190990158205662967002582003773⟩,⟨605674885841028626568377468863941039,605813267057210065139826637491327519⟩,⟨136141892426058723491046874888559418,136184288160859555060777221532346424⟩,⟨20473996281495881326100192100235913,20480945263456698514538323960314271⟩,⟨2065364281067696198011757704487203,2066032309669559544063224022104114⟩,⟨140496845914320568305144587626718,140536254085937926696283190915401⟩,⟨6490881010707134951879063865282,6492354439971202279376451940715⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P165


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P166
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨8,by decide⟩,⟨3,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨112219224101006454930015878861240987345,112219224101006454930015878861240987346⟩,⟨617205732555535502115087333736825430397,617205732555535502115087333736825430403⟩,⟨248116704487325271850265108162203823019,248228923711426278305195124041065064010⟩,⟨224438448202012909860031757722481974690,224438448202012909860031757722481974692⟩⟩
def K : DyadicBox := ⟨483502841635617490253241885834011890352,483619145417251612524407658873903294944⟩
def obs : Array DyadicBox := #[⟨6380734352599229134928225952456611418,6386693026870448361454951550947441357⟩,⟨5554633033249628892748765373305941243,5558063928600830123077702949114396551⟩,⟨3767679329317909818816885090912746740,3768630967490698893214011863291640188⟩,⟨1814327595400971610738051266408351190,1814560848149482174166959263037896769⟩,⟨595703101410422710261427930828539331,595846811085935969518657616019947895⟩,⟨131726788900364168745019228043531966,131767599691922741477053430768754312⟩,⟨19575582538472241033842483002904256,19582076275177077922552663621469154⟩,⟨1959166456995241814757909831409406,1959785447206895522851752935116845⟩,⟨132680330882433647196672836246951,132717022865491528555571652531415⟩,⟨6118538378362750682503814787943,6119929075702869016865314692983⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P166


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P167
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨8,by decide⟩,⟨3,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨119172785405231700225078854192361396444,119172785405231700225078854192361396445⟩,⟨655450319728774351237933698057987680442,655450319728774351237933698057987680448⟩,⟨263491028530967289197649346619311047537,263610201316372520897874425473503408937⟩,⟨238345570810463400450157708384722792888,238345570810463400450157708384722792890⟩⟩
def K : DyadicBox := ⟨500206801248906046858271669758465588769,500342498399417842907132108356249939074⟩
def obs : Array DyadicBox := #[⟨5610263190083795365153215801041756091,5616444498144564781987758983356897243⟩,⟨5086793155132533749609060033595975032,5090454327137528966937047210087902125⟩,⟨3611964294682034232372644012424826743,3613057354461927908897012621236029630⟩,⟨1801687266601100513896069445676583885,1801868783543126319716933348008379513⟩,⟨606852113476853471337769252309775587,606989436185940000573466509286510455⟩,⟨136757070102838931635455194914649319,136799686334985458976713324911128836⟩,⟨20605718186355256815256825509869991,20612737988866665672229411933371043⟩,⟨2081341072125319796284852336780477,2082016945322602969654398075308395⟩,⟨141689195693245706525856736149715,141729042474225825033985523043976⟩,⟨6548079653623102914029545048733,6549566464752225293546111234815⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P167
