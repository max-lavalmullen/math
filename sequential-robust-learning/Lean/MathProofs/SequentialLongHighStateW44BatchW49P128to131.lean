import MathProofs.SequentialLongHighStateW44Literals


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P128
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨6,by decide⟩,⟨4,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨84144658360116131876394556174209175153,84144658360116131876394556174209175154⟩,⟨462795620980638725320170058958150463341,462795620980638725320170058958150463347⟩,⟨186043839634216767578708363701176486263,186127984292576883710584758257350695441⟩,⟨168289316720232263752789112348418350306,168289316720232263752789112348418350308⟩⟩
def K : DyadicBox := ⟨430387771498938287635738779195579379331,430445975178950830896798718523289996904⟩
def obs : Array DyadicBox := #[⟨8962583277165226278404154257959592707,8966498347491042859247518234446429339⟩,⟨6930667516785982584012620417764370778,6932834272437947122690966143840534438⟩,⟨4025838188392669502244300935290576515,4026599469580371970774930706808134595⟩,⟨1693288751220406975203781096912943633,1693689916090453420657400704327025274⟩,⟨501640032749417521805784828980058890,501781115359874805234770370111421689⟩,⟨103022261167910673058377326134589138,103053804812304086687108927023161124⟩,⟨14560076893092109677475474637626629,14564611466190622938957274508299309⟩,⟨1412947860349441555419286430124842,1413371328560908308267140347510603⟩,⟨94205596536914105615765200307570,94231550827544497542262961177117⟩,⟨4324087051620863983399024832784,4325141589419394361770892793268⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P128


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P129
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨6,by decide⟩,⟨4,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨92802172438771869124560239690310294803,92802172438771869124560239690310294804⟩,⟨510411948413245280185081318296706621416,510411948413245280185081318296706621422⟩,⟨205185603262124602634402689955276061809,205278405434563374503527250194966372107⟩,⟨185604344877543738249120479380620589606,185604344877543738249120479380620589608⟩⟩
def K : DyadicBox := ⟨444532851545860148574281452810023891764,444605976215789810900872512003542603221⟩
def obs : Array DyadicBox := #[⟨8327669279500804766947636016688114918,8332349657368112379997764130768303734⟩,⟨6632555694957273989358554867133781827,6635150306350554536881282507604219571⟩,⟨4019039262629642143228276844095431659,4019800273456661390308665166033552191⟩,⟨1759240741681859770629212480164536444,1759616354949676898328797446610963302⟩,⟨537876632194249622650632346518481311,538022717256439636599903911343455383⟩,⟨113000246120338294312221917924601747,113034812702901437146646243971547722⟩,⟨16213128303518208412596219375646446,16218228454088629782318626899071593⟩,⟨1587567828475714955697817025580530,1588046203863484021615575336558755⟩,⟨106307775472253675230095109376039,106336775352315187200509737219835⟩,⟨4884596754345319410197167791166,4885749894360615028445665438266⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P129


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P130
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨6,by decide⟩,⟨5,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨83394143646666469388543930919164504324,83394143646666469388543930919164504325⟩,⟨458667790056665581636991620055404773782,458667790056665581636991620055404773788⟩,⟨184384451602779563818070631262272719060,184467845746426230287459175193191883567⟩,⟨166788287293332938777087861838329008648,166788287293332938777087861838329008650⟩⟩
def K : DyadicBox := ⟨429246925819813620284459802921506192765,429303944242209661767097310767621406444⟩
def obs : Array DyadicBox := #[⟨9007502301437696660329010454147299066,9011348602253704990506838908727392464⟩,⟨6949422213231434585931253904115723472,6951551338765802625793511457928224343⟩,⟨4022984869596018954918629041617300140,4023746833889082380075531562600497989⟩,⟨1686441653081367532379326567504694358,1686843887278736510648173251727869997⟩,⟨498257416955453052729908101467117620,498397902420679185125442826666740086⟩,⟨102125178282442283760970605248468466,102156455771353061252985159650336084⟩,⟨14414218857245735615918425273368487,14418706042698412334885320082938874⟩,⟨1397691021517237774412828741215467,1398109924835008779562433282220998⟩,⟨93152902833810332295054743951744,93178601229872049799660809497815⟩,⟨4275384808659899975524766551378,4276430862243927817356671194245⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P130


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P131
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨6,by decide⟩,⟨5,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨93552687152221531612410864945354965632,93552687152221531612410864945354965633⟩,⟨514539779337218423868259757199452310976,514539779337218423868259757199452310982⟩,⟨206844991293561806395040422394179829012,206938543980714027926652833259125183981⟩,⟨187105374304443063224821729890709931264,187105374304443063224821729890709931266⟩⟩
def K : DyadicBox := ⟨445847209469014021425861742008166331477,445921741496813018438515222774453384725⟩
def obs : Array DyadicBox := #[⟨8263673534288933242609852285773575103,8268416643326875132845849126692340418⟩,⟨6600241019830716262205174406931394550,6602871782264883330609628370589966110⟩,⟨4015132882159191629845408987558891693,4015895271280492302353775326021086786⟩,⟨1763798686219313051183852753881754060,1764170945323490865170169810598152710⟩,⟨540753935666719633229655865552891180,540900289737214592675656408539896912⟩,⟨113827700186758539009681954774095806,113862524686482545193333859394974138⟩,⟨16353187996272031486213360749418122,16358338899132893510067194780246543⟩,⟨1602534677117527837351190712306918,1603018020940300486007132712523041⟩,⟨107350869168263737957042061568163,107380142208539921613905284259634⟩,⟨4932997654611335815328438021430,4934159454117647077018989667737⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P131
