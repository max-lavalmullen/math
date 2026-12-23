import MathProofs.SequentialCompactRiskA1800W50Scalar


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P140
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨7,by decide⟩,⟨0,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨149358672884427801781735820895178618098,149358672884427801781735820895178618099⟩,⟨268845611191970043207124477611321512576,268845611191970043207124477611321512579⟩,⟨330232025747469869739417899999239924614,330381384420354297541199635820135103236⟩,⟨298717345768855603563471641790357236196,298717345768855603563471641790357236198⟩⟩
def K : DyadicBox := ⟨593268880660174482370137262066018584571,593807178108283403921527505737721009394⟩
def obs : Array DyadicBox := #[⟨2258368870926950347484674690748650820,2262963819884331243219716820712864426⟩,⟨1205728332329423851168968415946920022,1208828198486496036531543105903541700⟩,⟨721700601355775127020668276408554822,723576123804820523064065097500159654⟩,⟨321415206406802307422772951302869176,322248751618831035072103525482966084⟩,⟨71916392475174321705410834240126909,72127964548347514160860233494031350⟩,⟨8610558156161316983942667481914174,8640537752902583903516961800782837⟩,⟨610379201551618153494077424160375,612874824927084917823422550053752⟩]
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
end MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P140


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P141
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨7,by decide⟩,⟨0,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨150890474398753195391830009191675686127,150890474398753195391830009191675686128⟩,⟨271602853917755751705294016545016235028,271602853917755751705294016545016235031⟩,⟨333618838895643315011336150322794942026,333769729370042068206727980331986617716⟩,⟨301780948797506390783660018383351372254,301780948797506390783660018383351372256⟩⟩
def K : DyadicBox := ⟨599056691493329913157272902911350819078,599605507373820102088452623899950792074⟩
def obs : Array DyadicBox := #[⟨2350407050926027545259306142469060348,2355200451620670714470234994314635398⟩,⟨1220379559367328498681507137350936561,1223541315105565119980333765154600506⟩,⟨724586133316005678075938111745626488,726475013985254165620152906628073285⟩,⟨325383601410194747444637022139755613,326225864292719912116549735435254368⟩,⟨72730180683765008348253318811999472,72944227950628623966186731807034595⟩,⟨8644999877459676939415963545113947,8675203941501216873770460584139879⟩,⟨606531134061916792931603278580672,609024992002654951373666300707790⟩]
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
end MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P141


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P142
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨7,by decide⟩,⟨1,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨147844823389308747408824986318003631571,147844823389308747408824986318003631572⟩,⟨266120682100755745335884975372406536827,266120682100755745335884975372406536830⟩,⟨326884904513761640520912044749106029403,327032749337150949268320869735424033038⟩,⟨295689646778617494817649972636007263142,295689646778617494817649972636007263144⟩⟩
def K : DyadicBox := ⟨587661034667834296288245887423871187160,588189189555063127707386255942513778064⟩
def obs : Array DyadicBox := #[⟨2169535610830413221100777566003533090,2173939950761579933500240167379653301⟩,⟨1190819859823289913754296244624559791,1193858351002270666706177537103784764⟩,⟨718531496861957995643369956370959462,720392855045651873901164080257585527⟩,⟨317581865422382985498475057476663943,318406804656105570759495944928463200⟩,⟨71142743020527106063340043788792864,71351940715139856686221837719695057⟩,⟨8579753191726613235083228210067443,8609522451951643273228095924475266⟩,⟨614443434870477734071178978091456,616941729205929323814486641253382⟩]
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
end MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P142


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P143
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨7,by decide⟩,⟨1,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨152404323893872249764740843768850672654,152404323893872249764740843768850672655⟩,⟨274327783008970049576533518783931210776,274327783008970049576533518783931210780⟩,⟨336965960129351544229842005572928837237,337118364453245416479606746416697687914⟩,⟨304808647787744499529481687537701345308,304808647787744499529481687537701345310⟩⟩
def K : DyadicBox := ⟨604891014778932203053255973633943997670,605450484919254670025178979743926428164⟩
def obs : Array DyadicBox := #[⟨2443474832912688923187436664819146176,2448469916340004963858988402410469721⟩,⟨1234443017484999134638591134816807029,1237665713127024573133289114638561867⟩,⟨727122378355698679498846401715550785,729023485224826959438854493176781965⟩,⟨329398969228639454447461895432739838,330249865203286778981203491814069766⟩,⟨73566113414962944216896760206200731,73782682390188107606233842565661511⟩,⟨8682325440275251700411907523719922,8712763232387801703071172515994453⟩,⟨602985945543957459082192336397204,605478991969099287153842474985613⟩]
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
end MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P143
