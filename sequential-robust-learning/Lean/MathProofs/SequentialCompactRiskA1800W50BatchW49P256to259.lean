import MathProofs.SequentialCompactRiskA1800W50Scalar


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P256
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨12,by decide⟩,⟨8,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨240559897763646891665253641212300827296,240559897763646891665253641212300827297⟩,⟨433007815974564404997456554182141489132,433007815974564404997456554182141489135⟩,⟨531877933955423277471875800720397129151,532118493853186924363541054361609429982⟩,⟨481119795527293783330507282424601654592,481119795527293783330507282424601654594⟩⟩
def K : DyadicBox := ⟨1256779248550414921767366876248029626844,1258774216056077960179591516408478425208⟩
def obs : Array DyadicBox := #[⟨9364376938959102035827917016453162796,9389440538259918356486849270949666369⟩,⟨3228153762677107595018306247745652807,3235910567249209964892073250037837073⟩,⟨413905603690522650968034877812820641,414996853511704951210595008669894791⟩,⟨769230089235694736952528312450232533,770608241529508486206146405747525131⟩,⟨215987579251644279415771652904209947,216571255159059580019719234472183465⟩,⟨19606196419793472491614008257506035,19686347667889521960385993717934622⟩,⟨822453760900516166330803605085029,827006556028169395501682157198030⟩]
def chunk (j : Fin 7) : DyadicBox := obs[j.val]?.getD (integer 0)
theorem checked_T : shiftAffineDataW41 A B (compactRiskTimeBoxW50 p) = T := by decide +kernel
theorem checked_K : compactRiskCoeffW50 B W p = some K := by decide +kernel
theorem checked00 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 0 = some (chunk 0) := by decide +kernel
theorem checked01 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 1 = some (chunk 1) := by decide +kernel
theorem checked02 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 2 = some (chunk 2) := by decide +kernel
theorem checked03 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 3 = some (chunk 3) := by decide +kernel
theorem checked04 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 4 = some (chunk 4) := by decide +kernel
theorem checked05 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 5 = some (chunk 5) := by decide +kernel
theorem checked06 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 6 = some (chunk 6) := by decide +kernel
theorem chunks (j : Fin 7) :
    compactRiskChunkW50 T K NarrowObsCacheN7W40.table j = some (chunk j) := by
  fin_cases j
  · exact checked00
  · exact checked01
  · exact checked02
  · exact checked03
  · exact checked04
  · exact checked05
  · exact checked06

theorem checkedRow :
    compactRiskRowW50 (shiftAffineDataW41 A B (compactRiskTimeBoxW50 p)) K
      NarrowObsCacheN7W40.table p = some (row p) := by
  rw [checked_T, compactRiskRow_from_chunks_w50 _ _ _ _ _ chunks]
  decide +kernel

theorem checked : ∃ K, compactRiskCoeffW50 B W p = some K ∧
      compactRiskRowW50 (shiftAffineDataW41 A B (compactRiskTimeBoxW50 p)) K
        NarrowObsCacheN7W40.table p = some (row p) := ⟨K,checked_K,checkedRow⟩
#print axioms checked
end MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P256


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P257
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨12,by decide⟩,⟨8,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨259855347708321436957356075599123013079,259855347708321436957356075599123013080⟩,⟨467739625874978586523240936078421423541,467739625874978586523240936078421423545⟩,⟨574540173783098697112714283149660981917,574800029130807018549671639225260104934⟩,⟨519710695416642873914712151198246026158,519710695416642873914712151198246026160⟩⟩
def K : DyadicBox := ⟨1540913922497877643027013793718258564817,1543644558629980015918664694948494359907⟩
def obs : Array DyadicBox := #[⟨10341927383727380424151781217527336450,10372359367553399590101183523306332062⟩,⟨4685430781902814261121721820422209270,4695292122505479925077634891107712071⟩,⟨369561162978269737821861369048837102,370414558041878765540309417804064546⟩,⟨869255179150143616024634965175937562,870625584693733876444729024472468973⟩,⟨286624305073544677783510220574968397,287350015193482377576961995334709834⟩,⟨26416326977984706431955210394270321,26524665727670551642597334365858251⟩,⟨1038098167023026909194788748814286,1044114562306829703793462891409319⟩]
def chunk (j : Fin 7) : DyadicBox := obs[j.val]?.getD (integer 0)
theorem checked_T : shiftAffineDataW41 A B (compactRiskTimeBoxW50 p) = T := by decide +kernel
theorem checked_K : compactRiskCoeffW50 B W p = some K := by decide +kernel
theorem checked00 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 0 = some (chunk 0) := by decide +kernel
theorem checked01 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 1 = some (chunk 1) := by decide +kernel
theorem checked02 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 2 = some (chunk 2) := by decide +kernel
theorem checked03 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 3 = some (chunk 3) := by decide +kernel
theorem checked04 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 4 = some (chunk 4) := by decide +kernel
theorem checked05 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 5 = some (chunk 5) := by decide +kernel
theorem checked06 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 6 = some (chunk 6) := by decide +kernel
theorem chunks (j : Fin 7) :
    compactRiskChunkW50 T K NarrowObsCacheN7W40.table j = some (chunk j) := by
  fin_cases j
  · exact checked00
  · exact checked01
  · exact checked02
  · exact checked03
  · exact checked04
  · exact checked05
  · exact checked06

theorem checkedRow :
    compactRiskRowW50 (shiftAffineDataW41 A B (compactRiskTimeBoxW50 p)) K
      NarrowObsCacheN7W40.table p = some (row p) := by
  rw [checked_T, compactRiskRow_from_chunks_w50 _ _ _ _ _ chunks]
  decide +kernel

theorem checked : ∃ K, compactRiskCoeffW50 B W p = some K ∧
      compactRiskRowW50 (shiftAffineDataW41 A B (compactRiskTimeBoxW50 p)) K
        NarrowObsCacheN7W40.table p = some (row p) := ⟨K,checked_K,checkedRow⟩
#print axioms checked
end MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P257


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P258
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨12,by decide⟩,⟨9,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨240268088901055337867308719651806908464,240268088901055337867308719651806908465⟩,⟨432482560021899608161155695373252435234,432482560021899608161155695373252435238⟩,⟨531232744560233352024619579150145074613,531473012649134407362486887869796881525⟩,⟨480536177802110675734617439303613816928,480536177802110675734617439303613816930⟩⟩
def K : DyadicBox := ⟨1253062417446199832693641323193563590286,1255048121748806337042718927057382138340⟩
def obs : Array DyadicBox := #[⟨9346157964295664376143305180600458897,9371139371449861068331858213551120936⟩,⟨3209857684707591186892166070822047374,3217587708868022362797992267400984431⟩,⟨415450016111981495305134758941379728,416546049985348801801394693670602182⟩,⟨767475080880833321947282610105583613,768852550544810456204652704876883340⟩,⟨215062143263973801787136124704196108,215643773936677247358688958370096987⟩,⟨19523077629479157411066012994595250,19602874231852736722817224463247808⟩,⟨819925071043669249339643422531899,824460385467033853854430709466285⟩]
def chunk (j : Fin 7) : DyadicBox := obs[j.val]?.getD (integer 0)
theorem checked_T : shiftAffineDataW41 A B (compactRiskTimeBoxW50 p) = T := by decide +kernel
theorem checked_K : compactRiskCoeffW50 B W p = some K := by decide +kernel
theorem checked00 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 0 = some (chunk 0) := by decide +kernel
theorem checked01 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 1 = some (chunk 1) := by decide +kernel
theorem checked02 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 2 = some (chunk 2) := by decide +kernel
theorem checked03 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 3 = some (chunk 3) := by decide +kernel
theorem checked04 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 4 = some (chunk 4) := by decide +kernel
theorem checked05 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 5 = some (chunk 5) := by decide +kernel
theorem checked06 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 6 = some (chunk 6) := by decide +kernel
theorem chunks (j : Fin 7) :
    compactRiskChunkW50 T K NarrowObsCacheN7W40.table j = some (chunk j) := by
  fin_cases j
  · exact checked00
  · exact checked01
  · exact checked02
  · exact checked03
  · exact checked04
  · exact checked05
  · exact checked06

theorem checkedRow :
    compactRiskRowW50 (shiftAffineDataW41 A B (compactRiskTimeBoxW50 p)) K
      NarrowObsCacheN7W40.table p = some (row p) := by
  rw [checked_T, compactRiskRow_from_chunks_w50 _ _ _ _ _ chunks]
  decide +kernel

theorem checked : ∃ K, compactRiskCoeffW50 B W p = some K ∧
      compactRiskRowW50 (shiftAffineDataW41 A B (compactRiskTimeBoxW50 p)) K
        NarrowObsCacheN7W40.table p = some (row p) := ⟨K,checked_K,checkedRow⟩
#print axioms checked
end MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P258


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P259
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨12,by decide⟩,⟨9,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨260147156570912990755300997159616931911,260147156570912990755300997159616931912⟩,⟨468264881827643383359541794887310477439,468264881827643383359541794887310477442⟩,⟨575185363178288622559970504719913036455,575445510334859535550725805717072653390⟩,⟨520294313141825981510601994319233863822,520294313141825981510601994319233863824⟩⟩
def K : DyadicBox := ⟨1545857560076480671697915456571236827199,1548601444753686072090911068096415355671⟩
def obs : Array DyadicBox := #[⟨10353063950395591189954240792624293129,10383575225673619975916898213734060486⟩,⟨4710966287307191815646547317990631743,4720864735451393174425412468761091307⟩,⟨370156235064906527165116673608530013,371007656978862146945775091968677859⟩,⟨870430601953232313245582584230530057,871800001604234683492862797458641939⟩,⟨287839129971446858097009107090353944,288567039468995287452179317315797007⟩,⟨26542031084200335210235781576622732,26650874242950968629160957202077299⟩,⟨1042214758528521887576047268263053,1048258726318152122284737537659808⟩]
def chunk (j : Fin 7) : DyadicBox := obs[j.val]?.getD (integer 0)
theorem checked_T : shiftAffineDataW41 A B (compactRiskTimeBoxW50 p) = T := by decide +kernel
theorem checked_K : compactRiskCoeffW50 B W p = some K := by decide +kernel
theorem checked00 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 0 = some (chunk 0) := by decide +kernel
theorem checked01 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 1 = some (chunk 1) := by decide +kernel
theorem checked02 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 2 = some (chunk 2) := by decide +kernel
theorem checked03 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 3 = some (chunk 3) := by decide +kernel
theorem checked04 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 4 = some (chunk 4) := by decide +kernel
theorem checked05 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 5 = some (chunk 5) := by decide +kernel
theorem checked06 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 6 = some (chunk 6) := by decide +kernel
theorem chunks (j : Fin 7) :
    compactRiskChunkW50 T K NarrowObsCacheN7W40.table j = some (chunk j) := by
  fin_cases j
  · exact checked00
  · exact checked01
  · exact checked02
  · exact checked03
  · exact checked04
  · exact checked05
  · exact checked06

theorem checkedRow :
    compactRiskRowW50 (shiftAffineDataW41 A B (compactRiskTimeBoxW50 p)) K
      NarrowObsCacheN7W40.table p = some (row p) := by
  rw [checked_T, compactRiskRow_from_chunks_w50 _ _ _ _ _ chunks]
  decide +kernel

theorem checked : ∃ K, compactRiskCoeffW50 B W p = some K ∧
      compactRiskRowW50 (shiftAffineDataW41 A B (compactRiskTimeBoxW50 p)) K
        NarrowObsCacheN7W40.table p = some (row p) := ⟨K,checked_K,checkedRow⟩
#print axioms checked
end MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P259
