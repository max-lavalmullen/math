import MathProofs.SequentialCompactRiskA2700W50Scalar


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P328
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨16,by decide⟩,⟨4,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨323908242836016937149624116392524205494,323908242836016937149624116392524205495⟩,⟨874552255657245730303985114259815354833,874552255657245730303985114259815354838⟩,⟨716161124910433448037818921343871018347,716485033153269464974968545460263542556⟩,⟨647816485672033874299248232785048410988,647816485672033874299248232785048410990⟩⟩
def K : DyadicBox := ⟨3392882359736101047593659899277310547024,3401323004462551264562459558933339567452⟩
def obs : Array DyadicBox := #[⟨873569720475278820800486519858888032,880457715849837730327701948214488641⟩,⟨3185158470952238399722842261467465680,3201421368526182408029897599505565667⟩,⟨5235671240544440086438285236099399475,5249270438320637795961569640317971249⟩,⟨2914097984870823160256360751374578520,2917178573317425249523801388968885322⟩,⟨189139413215889555245777257008380505,189233992084788685171923158234966119⟩,⟨150863871894153607545601895605262286,150991430145841034358245419619061963⟩,⟨20292800892494168746578698681919742,20336014431089483647861053015484401⟩]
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
end MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P328


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P329
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨16,by decide⟩,⟨4,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨336639881186981256632220709798555263802,336639881186981256632220709798555263803⟩,⟨908927679204849392906995916456099212265,908927679204849392906995916456099212269⟩,⟨744310777304415558413839989364605688266,744647417185602539670472210074404243533⟩,⟨673279762373962513264441419597110527604,673279762373962513264441419597110527606⟩⟩
def K : DyadicBox := ⟨4051973024129575519615477946161242350244,4062705817156459812983096359748052167378⟩
def obs : Array DyadicBox := #[⟨610481572858838436087600178252031724,615788977917322234560130304992157463⟩,⟨2616189489258380251128879636503112106,2631423915273038728926212340911576718⟩,⟨4930945396552996106481665745067539267,4945907327964557643788002819974476850⟩,⟨3254865314138819398175149391368333025,3258775931952321195214644940087006585⟩,⟨330075439399091112602878806008024803,330241834571615629120259641785579179⟩,⟨138194693684869998178187538971562268,138289861068971798798699098178079640⟩,⟨24738485385048618830796947512167275,24782380296214387611364600491343127⟩]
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
end MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P329


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P330
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨16,by decide⟩,⟨5,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨322804544728002727608667314546870277804,322804544728002727608667314546870277805⟩,⟨871572270765607364543401749276549750070,871572270765607364543401749276549750075⟩,⟨713720848393614030742763432463130184224,714043652938342033470372099777677054505⟩,⟨645609089456005455217334629093740555608,645609089456005455217334629093740555610⟩⟩
def K : DyadicBox := ⟨3342144578511119264439340961348221330615,3350413326076958104069392993146082141398⟩
def obs : Array DyadicBox := #[⟨899972845235361178323579298799443348,907007498921933075601264929278478777⟩,⟨3235963137638517588173069300717621024,3252294475017931405530369963061430842⟩,⟨5257454024795462585409354023309464579,5270926903994077066940656313892649123⟩,⟨2877655210279322733815993193874173545,2880666479038722343147795304003152597⟩,⟨181202234805369732164211954724419121,181293209258340558778919159077465838⟩,⟨151286532148593072301857719664450516,151416725078199727516918823419829230⟩,⟨19920066425207193890823780297472778,19963097779549566325681875894271469⟩]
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
end MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P330


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P331
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨16,by decide⟩,⟨5,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨337743579294995466173177511644209191492,337743579294995466173177511644209191493⟩,⟨911907664096487758667579281439364817028,911907664096487758667579281439364817032⟩,⟨746751053821234975708895478245346522388,747088797400529971175068655756990731583⟩,⟨675487158589990932346355023288418382984,675487158589990932346355023288418382986⟩⟩
def K : DyadicBox := ⟨4116139559951572192105354764937134464065,4127100984949509109299030211428014518001⟩
def obs : Array DyadicBox := #[⟨591047300531852809914040068082206960,596228183788102508432168198592094632⟩,⟨2568710781071587927986508393230124069,2583836509142830933940206986213132973⟩,⟨4900408074890351572110477616420863179,4915478453951221940057386554108561786⟩,⟨3277539041325714127078150517642668165,3281524189338575013460669546740236145⟩,⟨346213895187271526346387553269523035,346389003951180887056502095221761772⟩,⟨136405139172722016014994298637014759,136497424423793124613263060785941371⟩,⟨25130209600259328035647618140444165,25174033177952061198980347632411368⟩]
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
end MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P331
