import MathProofs.SequentialCompactRiskA1800W50Scalar


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P184
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨9,by decide⟩,⟨2,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨186417628796970047820214595574037097904,186417628796970047820214595574037097905⟩,⟨335551731834546086076386272033266776226,335551731834546086076386272033266776230⟩,⟨412169377270100775730494470814196023465,412355794898897745778314685409770060567⟩,⟨372835257593940095640429191148074195808,372835257593940095640429191148074195810⟩⟩
def K : DyadicBox := ⟨771486007489040977516263868666259509812,772369546223421206392199415992981773292⟩
def obs : Array DyadicBox := #[⟨5004625507785605156137928608269291050,5015628615459169357861480664043780414⟩,⟨1513720042456284069547106623066052847,1518273223082708483268399702917394383⟩,⟨704554866345315191756916023956146672,706461043281406454323623514351204056⟩,⟨452012191109799035520681464226354310,453073683971060309262274106771986337⟩,⟨102865747416175144313316663622017526,103165839799728187445095973119342866⟩,⟨10504335766826145317743541712327583,10543939309566160933547098169007615⟩,⟨585236626154505806306681252299090,587970137205944883771769365822975⟩]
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
end MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P184


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P185
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨9,by decide⟩,⟨2,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨193897957761725881932968789202645020781,193897957761725881932968789202645020782⟩,⟨349016323971106587479343820564761037405,349016323971106587479343820564761037408⟩,⟨428708384611175924953793992927048140946,428902282568937650835726961716250785970⟩,⟨387795915523451763865937578405290041562,387795915523451763865937578405290041564⟩⟩
def K : DyadicBox := ⟨819235310506615325661234186308729346595,820218098425025965763337241949752822857⟩
def obs : Array DyadicBox := #[⟨5649521269401006658964472390815871866,5662207012792350752633783508708257938⟩,⟨1601995279321366370584471560163851398,1606855135730237225294812469354788547⟩,⟨679592963530144992188993183949757966,681431742194728809568930873002500367⟩,⟨488597110024488196094286968359642236,489710175841161290511487590078588591⟩,⟨112698774397637916495066446946482395,113025957850590492329986642764179394⟩,⟨11204919743011032105671315087051982,11247802044107578387286456987152448⟩,⟨596518376324544471480913953912477,599377846177385252594187752427070⟩]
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
end MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P185


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P186
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨9,by decide⟩,⟨3,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨185044880555652931571398328174281935004,185044880555652931571398328174281935005⟩,⟨333080785000175276828516990713707483006,333080785000175276828516990713707483010⟩,⟨409134230908548631704361703593337358293,409319275789104284635933101921511640232⟩,⟨370089761111305863142796656348563870008,370089761111305863142796656348563870010⟩⟩
def K : DyadicBox := ⟨763226250752931708645850802375924651047,764092888531490459876816536181868950219⟩
def obs : Array DyadicBox := #[⟨4888005995155706549766094558111245805,4898713368646674917270044198527965493⟩,⟨1499951056854381031803806335644720144,1504449630017341008273334838579026680⟩,⟨708359035606037787163355911465350966,710275041844495660328009879684502932⟩,⟨445686773560482669143683536716795354,446738965728206328315084152477800533⟩,⟨101215878322315227712064783396145349,101511388081912265336093709603099322⟩,⟨10389297357027300843103161005137727,10428357267405251926055422259189748⟩,⟨583765602426079072287302440442552,586479149142366899011705035543725⟩]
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
end MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P186


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P187
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨9,by decide⟩,⟨3,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨195270706003042998181785056602400183681,195270706003042998181785056602400183682⟩,⟨351487270805477396727213101884320330625,351487270805477396727213101884320330628⟩,⟨431743530972728068979926760147906806118,431938801678731111978108545204509206305⟩,⟨390541412006085996363570113204800367362,390541412006085996363570113204800367364⟩⟩
def K : DyadicBox := ⟨828526196128685756508231811506300886861,829528593581481160551610983063568042618⟩
def obs : Array DyadicBox := #[⟨5769037480321794469931792451185654886,5782044506128530430855374237650661024⟩,⟨1621146392092722576888033127219670219,1626064695118827129962444928065716672⟩,⟨674242140734435669699329587232285578,676066111552499157354639206197109752⟩,⟨495691067852658238387016398114274773,496813715913961333232126523403714894⟩,⟨114665663113567135067007868276150808,114998219025811371285207962719863069⟩,⟨11347779342862487899654314185279940,11391324700867929386427497429954029⟩,⟨599200930936912130769979971607222,602086808705340714176725765599113⟩]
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
end MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P187
