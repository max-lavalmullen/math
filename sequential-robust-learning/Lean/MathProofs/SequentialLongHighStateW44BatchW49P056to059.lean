import MathProofs.SequentialLongHighStateW44Literals


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P056
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨2,by decide⟩,⟨8,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨27467783710904500947022633051657277979,27467783710904500947022633051657277980⟩,⟨151072810409974755208624481784115028884,151072810409974755208624481784115028890⟩,⟨60731269784809851593867041677214241611,60758737568520756094814064310265898892⟩,⟨54935567421809001894045266103314555958,54935567421809001894045266103314555960⟩⟩
def K : DyadicBox := ⟨376588868686959707621020692624515806536,376594295263092216544730988959306829688⟩
def obs : Array DyadicBox := #[⟨5748513505539410872610969048596682252,5748723563792776736650168775472844118⟩,⟨4076018854454011784616902625545436353,4076291549859560374834851494748945394⟩,⟨2048636350497723752283633487634353425,2048860575802577121064109944975636423⟩,⟨729426203042955012621133492667505315,729534945612583421149993601667228697⟩,⟨183828528606435111071462985078924398,183862521676054810686193397360906951⟩,⟨32756757529379440363987427071453122,32763844108957667800584976327013939⟩,⟨4122184338558490830646270166369744,4123185940147639093036789056327708⟩,⟨365882767328617825438333276642600,365979618991587375730927652663668⟩,⟨22876320403978720668952578720644,22882762461777600747805169848216⟩,⟨1006270088678986921478360535534,1006565840901055626748671975316⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P056


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P057
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨2,by decide⟩,⟨8,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨40588689673283191745652288434696364311,40588689673283191745652288434696364312⟩,⟨223237793203057554601087586390830003710,223237793203057554601087586390830003716⟩,⟨89741592867629136949637209729113661491,89782181557302420141382862017548357859⟩,⟨81177379346566383491304576869392728622,81177379346566383491304576869392728624⟩⟩
def K : DyadicBox := ⟨383754738395631919162811268856924465578,383766813160981618076869513126545415825⟩
def obs : Array DyadicBox := #[⟨7753519912783463801835313996371400117,7754140277731986909556222816282728605⟩,⟨5542326092031987115770982105304488296,5542863044172909185824914369599345719⟩,⟨2828641482105860409967297710062789404,2829078713623884933012065068131118304⟩,⟨1028629768637668218419357267786844501,1028840139780900483440914851183618593⟩,⟨265799109967165846642496188677877567,265864159955813782379634153935242868⟩,⟨48658281573230205395749895935134637,48671652880506161985653171018637261⟩,⟨6291801008682122655775046768559798,6293658051490969150354291478680340⟩,⟨573085373271614129545731117390243,573261183642995961613657412841528⟩,⟨36682537745706051232880065064859,36693943608341520142090173833596⟩,⟨1646807071890030583195159149752,1647315840119039125883674175626⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P057


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P058
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨2,by decide⟩,⟨9,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨27269353684342244364420086390521413173,27269353684342244364420086390521413174⟩,⟨149981445263882344004310475147867772451,149981445263882344004310475147867772457⟩,⟨60292540996080702289732811009442844525,60319810349765044534097231095833365941⟩,⟨54538707368684488728840172781042826346,54538707368684488728840172781042826348⟩⟩
def K : DyadicBox := ⟨376502535899273392741184942104835581529,376507883127659877712178739324553019401⟩
def obs : Array DyadicBox := #[⟨5713264184788505486152322322122089645,5713470285966926692345757409414055939⟩,⟨4050667140374095034945155754017166301,4050936237115137746675229853103624307⟩,⟨2035546304335941110837536650086198731,2035767591026308856592112301783708044⟩,⟨724589177436408824433609169020438014,724696509764864893886891673348686109⟩,⟨182554528300678019939938001928926940,182588086765727421142272422391275685⟩,⟨32518601428540138783507004933388159,32525599039803234642270630135918226⟩,⟨4090714295656610226119332008640088,4091703601342965722154470708779926⟩,⟨362953683910768628452848383908126,363049378199006822390024001622198⟩,⟨22684859548016503320415013397809,22691227035842003969114107205619⟩,⟨997501773431836271261758774212,997794227153921828811040589475⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P058


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P059
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨2,by decide⟩,⟨9,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨40787119699845448328254835095832229117,40787119699845448328254835095832229118⟩,⟨224329158349149965805401593027077260143,224329158349149965805401593027077260149⟩,⟨90180321656358286253771440396885058577,90221108776058131702099695231980890810⟩,⟨81574239399690896656509670191664458234,81574239399690896656509670191664458236⟩⟩
def K : DyadicBox := ⟨383885565907001938780218590628130913626,383897763181882245117346299962094545535⟩
def obs : Array DyadicBox := #[⟨7778458112696487690939929605423926533,7779087090028574225487240535684040670⟩,⟨5561046687335325167956411209131382391,5561588074362084904292310821328434974⟩,⟨2839044872009061481111724015992009337,2839485442105646925408368517658016396⟩,⟨1032825092399965410475584458356581921,1033037053469530533320444999432381621⟩,⟨267004303714151837632540732652843533,267069837716710659603599778760110186⟩,⟨48901624017518216398157385192988064,48915092607066396380605601257105930⟩,⟨6326047694704887977186309384419241,6327917835630923830635803409043965⟩,⟨576429284961474248513127683770535,576606284911117860437038080604002⟩,⟨36908569587395923604741892323619,36920048550972084217274696735880⟩,⟨1657376102099797382942004537410,1657887912184502487167836644737⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P059
