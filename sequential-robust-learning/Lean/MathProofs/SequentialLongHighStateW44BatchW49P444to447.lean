import MathProofs.SequentialLongHighStateW44Literals


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P444
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨22,by decide⟩,⟨2,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨303710818380827633518700720854864696532,303710818380827633518700720854864696533⟩,⟨1670409501094551984352853964701755830926,1670409501094551984352853964701755830932⟩,⟨671504619440009897709847293810105844032,671808330258390725343365994530960708732⟩,⟨607421636761655267037401441709729393064,607421636761655267037401441709729393066⟩⟩
def K : DyadicBox := ⟨2597569840246319831683395317252783376645,2602149976653213840326022813668473179473⟩
def obs : Array DyadicBox := #[⟨132027434738300103119083358523853,133573639175741714641640034132778⟩,⟨839187237013641892231235974074909,848010374309495849165406436293617⟩,⟨4041499154627663895769249416815710,4079202027081212441967269917871956⟩,⟨12922131919495243323527260719209874,13024834812782500854055520108242214⟩,⟨24707553394107652367802770643015266,24860233045061640718144371422419188⟩,⟨23267040420198729555865443315302162,23360417683869514693733428895128379⟩,⟨8939768818436345400593406490817068,8957244787964458710399806884329631⟩,⟨1421559626554417720336109102125503,1422444332243432623629167784746551⟩,⟨118805775920622732248530045884573,118818308976449274107234321565167⟩,⟨6796934674934275532613114984879,6800954049188643919908360251714⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P444


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P445
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨22,by decide⟩,⟨2,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨308797442076861600715373572522318084088,308797442076861600715373572522318084089⟩,⟨1698385931422738803934554648872749462484,1698385931422738803934554648872749462490⟩,⟨682751144431940999181690968846845283918,683059941874017860782406342419367602006⟩,⟨617594884153723201430747145044636168176,617594884153723201430747145044636168178⟩⟩
def K : DyadicBox := ⟨2774147945454382744623464259484908079118,2779204801457332794102182751465169109918⟩
def obs : Array DyadicBox := #[⟨81483816202590834342482434050135,82471296178188004497220124642665⟩,⟨541173960930761972125659825295931,547079406709261486458863678955837⟩,⟨2723180368605980322694919073455997,2749668776367606702020758602424330⟩,⟨9174529995971464852478150289372976,9251256721980227307098476901409748⟩,⟨18815752489419472122115502809785491,18940303990807202894440996390478262⟩,⟨19412785918280303982096545561192936,19498671784484014280723804625287635⟩,⟨8171724805204779315721135787482249,8190006228844037914018409640220361⟩,⟨1375214094379622157169663132518485,1376255805759651435847443681671021⟩,⟨116290501409885565628932959008670,116303477858671252331073573607899⟩,⟨6541141247960735232011651020084,6544544539801795322990169242957⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P445


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P446
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨22,by decide⟩,⟨3,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨302777349576731994469505659023031185760,302777349576731994469505659023031185761⟩,⟨1665275422672025969582281124626671521680,1665275422672025969582281124626671521686⟩,⟨669440719914154439772077012099921951715,669743497263731171766546517758944982904⟩,⟨605554699153463988939011318046062371520,605554699153463988939011318046062371522⟩⟩
def K : DyadicBox := ⟨2566712000993506936871727369909961516312,2571209926036800804467413104357625926658⟩
def obs : Array DyadicBox := #[⟨144113862861069806666789181369788,145790935134101229443341855945692⟩,⟨908611739278914526469355841538854,918098876436774082930486990872915⟩,⟨4340340203607184061273854768101941,4380515393449839818416887873222978⟩,⟨13742373897150220506379410919274398,13850551813068642410519481965671768⟩,⟨25933115901257941879670280453280866,26091294877414706536220562784084337⟩,⟨24014567914748180904259450942237626,24109189365242634027739564736799107⟩,⟨9078293803130686114067239037147566,9095597125892058671413342388219588⟩,⟨1429763393726566078979566166590931,1430619978214760135476786298489830⟩,⟨119302462670823724649756325270364,119315467364154056584760692546516⟩,⟨6847180972214334854646228248093,6851314263162831369679777178537⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P446


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P447
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨22,by decide⟩,⟨3,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨309730910880957239764568634354151594860,309730910880957239764568634354151594861⟩,⟨1703520009845264818705127488947833771730,1703520009845264818705127488947833771736⟩,⟨684815043957796457119461250557029176235,685124774868677414359225819191383327833⟩,⟨619461821761914479529137268708303189720,619461821761914479529137268708303189722⟩⟩
def K : DyadicBox := ⟨2808165797687666757815986849060936618869,2813315686120206827029226743961416949637⟩
def obs : Array DyadicBox := #[⟨74505313712265558130502525555528,75413845631717572870170335247926⟩,⟨498805847582953732399458388557055,504285709602272946088840401284449⟩,⟨2530050632091171851384128050153876,2554846212198194208151820736444585⟩,⟨8604444044409392370061160056298716,8677060439361258882338148195343322⟩,⟨17870144406305380478055978327659456,17989891998220760407999808482096556⟩,⟨18747493382837950963692152880822773,18831891043372951758893410208052859⟩,⟨8028781835826180164631670669702675,8047183685977978722836864896775623⟩,⟨1366360754371196628964618476113273,1367431957237036413869643477492638⟩,⟨115860550834026729484514925657830,115874051696878659528980693161491⟩,⟨6497589440864669275410945878587,6500881364533172756055941093183⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P447
