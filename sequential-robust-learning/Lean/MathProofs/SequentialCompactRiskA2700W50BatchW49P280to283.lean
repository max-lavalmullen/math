import MathProofs.SequentialCompactRiskA2700W50Scalar


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P280
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨14,by decide⟩,⟨0,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨289474941616578933796066541602377293403,289474941616578933796066541602377293404⟩,⟨781582342364763121249379662326418692187,781582342364763121249379662326418692192⟩,⟨640029095914256022623103123482856195713,640318570855872601556899190024458573010⟩,⟨578949883233157867592133083204754586806,578949883233157867592133083204754586808⟩⟩
def K : DyadicBox := ⟨2172415569384487020383206013157200158218,2176941676860620622696575509777585079240⟩
def obs : Array DyadicBox := #[⟨2009579752756383473309116587619665820,2021441255840835866917330333948170786⟩,⟨4776779739084175616025710422455114913,4793533573324341449070193315096223424⟩,⟨5411991780835093364695156617083433985,5421326907726014347328617832232588646⟩,⟨1432418020678332718651785824709054373,1433607222181387863723673551337363927⟩,⟨218853735537158836091801604150221054,219017658524694314196402312555903427⟩,⟨128747604839766724389189007707175085,128926856679255786748071049342883650⟩,⟨10551270877295301745826027696629057,10582888581531584519654537352019392⟩]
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
end MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P280


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P281
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨14,by decide⟩,⟨0,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨291006743130904327406160729898874361433,291006743130904327406160729898874361434⟩,⟨785718206453441683996633970726960775868,785718206453441683996633970726960775873⟩,⟨643415909062429467895021373806411213128,643706915805560372222427534536310087493⟩,⟨582013486261808654812321459797748722866,582013486261808654812321459797748722868⟩⟩
def K : DyadicBox := ⟨2213576454708625626829333509394175280867,2218225989090308183824295595489563989537⟩
def obs : Array DyadicBox := #[⟨1944546826078148786960747897214627747,1956182220389091770076140821864395126⟩,⟨4709288684255831969752504808695172718,4726090413007175249842192307351240522⟩,⟨5431659266043229946185005095968003794,5441191375035656430529788955735239582⟩,⟨1503423182544647432276453244802239632,1504680863262444949219097762704572102⟩,⟨209768226244085562435853614029108960,209922891390697302830404769417775993⟩,⟨130738377058968212815023272938418764,130916954895725950972449230278750229⟩,⟨10889010491888156996199880502719333,10921286561385835880066063328310122⟩]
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
end MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P281


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P282
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨14,by decide⟩,⟨1,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨287961092121459879423155707025202306876,287961092121459879423155707025202306877⟩,⟨777494948727941674442520408968046228565,777494948727941674442520408968046228569⟩,⟨636681974680547793404597268232722300502,636969935772669253284020423939747502813⟩,⟨575922184242919758846311414050404613752,575922184242919758846311414050404613754⟩⟩
def K : DyadicBox := ⟨2132696657670527958903457948003286545031,2137104333065359945809556457962393173848⟩
def obs : Array DyadicBox := #[⟨2075208470055448057910478521588752499,2087292395280546645795219614379500290⟩,⟨4842760303079761021064809338731542651,4859461016133012582769593550955278949⟩,⟨5389460422846608245075370984501311684,5398600824959532725165802961388635150⟩,⟨1363056516697103408902618313103667524,1364179934784908433416686038450480999⟩,⟨227974798096487026565297247226482453,228148165632218824255015855131135366⟩,⟨126739613028499209047863941700358256,126919373685997032320015889919422926⟩,⟨10226549355480413297120696372572930,10257514829182820532320695526482836⟩]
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
end MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P282


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P283
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨14,by decide⟩,⟨1,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨292520592626023381779071564476049347960,292520592626023381779071564476049347961⟩,⟨789805600090263130803493224085333239491,789805600090263130803493224085333239496⟩,⟨646763030296137697113527229056545108339,647055550888763720495306300621021157691⟩,⟨585041185252046763558143128952098695920,585041185252046763558143128952098695922⟩⟩
def K : DyadicBox := ⟨2255240602385203207405603279972118466822,2260015780129688832584050148519356358597⟩
def obs : Array DyadicBox := #[⟨1881636501546534924225686695864709743,1893047602939424383905114026810739114⟩,⟨4641927455379901392241125066729626918,4658770622233553823276830024319089674⟩,⟨5448070656117095040096072845722106997,5457797315830935629985491102215773905⟩,⟨1574235740035818472084427173826908350,1575562930347942029449800671000230778⟩,⟨201003174972631595653251813001305442,201149026211254857156734305607012724⟩,⟨132659652079522282817472460947952383,132837405206607018337572449814310523⟩,⟨11231909823013177625625669172212703,11264833701595816442486076160125435⟩]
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
end MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P283
