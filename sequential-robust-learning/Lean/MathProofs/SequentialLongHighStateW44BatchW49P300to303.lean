import MathProofs.SequentialLongHighStateW44Literals


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P300
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨15,by decide⟩,⟨0,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨210454254976111213519860232586887287972,210454254976111213519860232586887287973⟩,⟨1157498402368611674359231279227880083846,1157498402368611674359231279227880083852⟩,⟨465314357752181893092410974249607793705,465524812007158004305930834482194680997⟩,⟨420908509952222427039720465173774575944,420908509952222427039720465173774575946⟩⟩
def K : DyadicBox := ⟨944039800684027241993876461590373085698,944838709989026259041556416550545628072⟩
def obs : Array DyadicBox := #[⟨170932569621071337166579739986424699,171820893962764403903496441157052076⟩,⟨411703297784592810510172032672666852,413357071061516510316986787710143848⟩,⟨711668610785613547494522147408754272,713693664881997287693330167599763587⟩,⟨693169752829476182875701410687760784,694362669778254402777321316122046900⟩,⟨364954262308424455599462475595047093,365245058117675907190366061235394900⟩,⟨108641396011641405478463325343572177,108660663300543296483228846318158593⟩,⟨20114621396470344866720657667450262,20120017158561313166680692566333844⟩,⟨2478400005448196296458658079977424,2479671277791816154842715971003764⟩,⟨202491066553810612669889563050227,202603370994495131810333866874506⟩,⟨10646533820286051604941289544783,10651180414557221948116463553360⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P300


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P301
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨15,by decide⟩,⟨0,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨211495880005852481174724280628505294232,211495880005852481174724280628505294233⟩,⟨1163227340032188646460983543456779118276,1163227340032188646460983543456779118282⟩,⟨467617390692939835877315384469625205546,467828886572945688358490108750253710844⟩,⟨422991760011704962349448561257010588464,422991760011704962349448561257010588466⟩⟩
def K : DyadicBox := ⟨952839090657181211067205313594684767821,953653451654716658911997519942926242813⟩
def obs : Array DyadicBox := #[⟨160846265501535603115681917294082560,161692376356697197233126640443697135⟩,⟨392519826676008934613646601017894654,394120703644079945845538102644268918⟩,⟨687443737089528810712950715641917239,689438170870757892701679871052294146⟩,⟨677910683741975102882594526779838787,679106585715407298862129438746137686⟩,⟨360268232120680714217282608575345678,360565319169477775748029299372460553⟩,⟨107767939811075810908908448198585796,107788313501094802392859125113710849⟩,⟨19986864120287690389104139129223088,19992062886828837008031138829352400⟩,⟨2466594231630887167348142241487437,2467857356838283053934638292915330⟩,⟨202125177694252266600262087827535,202238259193340668480746200484606⟩,⟨10660739684837817783208674163487,10665454482280816993227618634087⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P301


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P302
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨15,by decide⟩,⟨1,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨209424837319430256546280865074408297134,209424837319430256546280865074408297135⟩,⟨1151836605256866411004544757909245634237,1151836605256866411004544757909245634243⟩,⟨463038315313260297223826992679516744963,463247740150579727480373273544591153263⟩,⟨418849674638860513092561730148816594268,418849674638860513092561730148816594270⟩⟩
def K : DyadicBox := ⟨935465572730450037934278648024979372660,936249497059936861962289470933457593152⟩
def obs : Array DyadicBox := #[⟨181437002067322372516007489327627738,182368586088128143624771954859602957⟩,⟨431365932464851578098331403369163483,433072625206122851897328532030919228⟩,⟨736093188060024485139169593030955506,738147645397185929389816156897255295⟩,⟨708328169916625473853786684815802845,709517466156616357615108099451037180⟩,⟨369572783081340247556648919058784181,369857299206466911847320010403512046⟩,⟨109503620682610586621851393792265609,109521850885971393455543804801481055⟩,⟨20240320465108793340703828453633943,20245907370193915224101977126880176⟩,⟨2489786494411655353797500447279003,2491065151827638184913506418858727⟩,⟨202821146095933789220433709943226,202932654951155939704983139509558⟩,⟨10631261076116945444980490919305,10635840934293165566109192326196⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P302


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P303
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨15,by decide⟩,⟨1,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨212525297662533438148303648140984285071,212525297662533438148303648140984285072⟩,⟨1168889137143933909815670064775413567890,1168889137143933909815670064775413567896⟩,⟨469893433131861431745899366039716254291,470105958429523965184047669687857238580⟩,⟨425050595325066876296607296281968570142,425050595325066876296607296281968570144⟩⟩
def K : DyadicBox := ⟨961659112391383993369774522035294793820,962489035398822526081930814192832765787⟩
def obs : Array DyadicBox := #[⟨151392361594112633071399094333709381,152198270058298759171024342514747046⟩,⟨374251017790289174698661084035484180,375800305128861474272631833505664918⟩,⟨663990414147856651768114436149893876,665953773150200995853032283899892528⟩,⟨662913948029181223533822452410995046,664112120000729578053605165095404534⟩,⟨355624801411829715512663435904464331,355928038539302533960820706424543314⟩,⟨106903811448109400186315709320239881,106925370177480394289903268995083205⟩,⟨19860135705608323365986785664796148,19865136358792245140081223140098040⟩,⟨2454656715297745811398346962011035,2455911119833589974191710069759114⟩,⟨201732065994906968572115684010745,201845886068877389805049078414612⟩,⟨10673522440141521831762418157692,10678305277753239208350551507335⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P303
