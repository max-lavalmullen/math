import MathProofs.SequentialCompactRiskA1800W50Scalar


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P116
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨5,by decide⟩,⟨8,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨100443629031495759650922920505102151991,100443629031495759650922920505102151992⟩,⟨180798532256692367371661256909183873583,180798532256692367371661256909183873586⟩,⟨222080863788637124588190577236780858052,222181307417668620347841500157285960207⟩,⟨200887258062991519301845841010204303982,200887258062991519301845841010204303984⟩⟩
def K : DyadicBox := ⟨458387263388482333363017891835021298562,458696118278180126576947347972030824862⟩
def obs : Array DyadicBox := #[⟨423864480163918109380810812616757819,424694352061646779531281927285752926⟩,⟨558608865624040661713260213684013044,559798962328652094447340871541358386⟩,⟨462771896702956368537465183091469465,463825258161147749811209227640388293⟩,⟨210457296515382913265644218516223228,210974392571269740238592356788366653⟩,⟨54875932729997976277240295213865139,55024061175640901435522261364309298⟩,⟨8685379675622698090512952098987627,8711396917870553013980464175802868⟩,⟨875078811329748561082198289411526,877990573757284620570656054061021⟩]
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
end MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P116


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P117
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨5,by decide⟩,⟨8,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨119739078976170304943025354891924337774,119739078976170304943025354891924337775⟩,⟨215530342157106548897445638805463807992,215530342157106548897445638805463807996⟩,⟨264743103616312544229029059666044710818,264862842695288714533972085020936635159⟩,⟨239478157952340609886050709783848675548,239478157952340609886050709783848675550⟩⟩
def K : DyadicBox := ⟨501396234699449889891234231090795673926,501774781830087585079004376251649503355⟩
def obs : Array DyadicBox := #[⟨906500959334726849963523846376293016,908288690214313577856447264602118683⟩,⟨839690705365354512847200121827563179,841585790441525416410101311388796410⟩,⟨601280262887509884420602129164412051,602727437503572503835936981754393023⟩,⟨255486683365553648673539037070111055,256143175014697585571615710614660274⟩,⟨60796556279761832956318673496321085,60969676605260885788789851676675789⟩,⟨8500124997756766870365128904905128,8527491717849995777310902430707108⟩,⟨740280403820303955969316952346666,742977357836676040126033773019766⟩]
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
end MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P117


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P118
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨5,by decide⟩,⟨9,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨100151820168904205852977998944608233159,100151820168904205852977998944608233160⟩,⟨180273276304027570535360398100294819685,180273276304027570535360398100294819689⟩,⟨221435674393447199140934355666528803514,221535826213616103346787333665473411751⟩,⟨200303640337808411705955997889216466318,200303640337808411705955997889216466320⟩⟩
def K : DyadicBox := ⟨457821216497159451836008677835653814379,458129177820459405832954235993906162071⟩
def obs : Array DyadicBox := #[⟨418532073540041573027142939456918203,419351471158597193370836874147709059⟩,⟨554479421346107398513230767671798290,555659897791619097636698566702703067⟩,⟨460422117414109472177545379472242372,461469278760303722080921796258453019⟩,⟨209697290446770801883035726477967411,210212093266209609463827225139210634⟩,⟨54770614686072823279576543582745901,54918311915456401893038933924795021⟩,⟨8686542691025112098203363481527813,8712530800374630780848049560405711⟩,⟨877221331843942680485438553446731,880135811152801828200667505918957⟩]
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
end MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P118


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P119
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨5,by decide⟩,⟨9,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨120030887838761858740970276452418256606,120030887838761858740970276452418256607⟩,⟨216055598109771345733746497614352861890,216055598109771345733746497614352861893⟩,⟨265388293011502469676285281236296765355,265508323899341231535026251512749183615⟩,⟨240061775677523717481940552904836513212,240061775677523717481940552904836513214⟩⟩
def K : DyadicBox := ⟨502137312290156010817972618152852857919,502517090433024562342578265626580077244⟩
def obs : Array DyadicBox := #[⟨915983844754838495723617230341616430,917790608020785514778655068170619144⟩,⟨843894415966957337249776596901133450,845800988464215908344085526352115800⟩,⟨603056400482211975705645078621951585,604509083426691005839760541070153339⟩,⟨256110479142454734048981466268658540,256768893624514573981905545134958936⟩,⟨60880629617491131286650618451948151,61054094498596776899767729166556839⟩,⟨8497356792927261572145500019636787,8524740152071010969491371420309578⟩,⟨738478679721560529881609401914319,741172421742726827094569540663736⟩]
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
end MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P119
