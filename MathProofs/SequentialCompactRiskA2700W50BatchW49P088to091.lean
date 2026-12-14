import MathProofs.SequentialCompactRiskA2700W50Scalar


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P088
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨4,by decide⟩,⟨4,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨83708925009472139410771452323040762113,83708925009472139410771452323040762114⟩,⟨226014097525574776409082921272210057705,226014097525574776409082921272210057708⟩,⟨185080433195942900237215681086243125031,185164142120952372376626452538566165797⟩,⟨167417850018944278821542904646081524226,167417850018944278821542904646081524228⟩⟩
def K : DyadicBox := ⟨429517214790457592566831704395607153854,429781320731083904130455427641489466215⟩
def obs : Array DyadicBox := #[⟨1237790830056626174169891931958294456,1239053544198440839991004020636249597⟩,⟨1161657384366984393699461869524262178,1163052373565043558330476859793400102⟩,⟨860096817029757312999422448234873113,861228604325517567721844515164701159⟩,⟨391361450369213312519400390712685164,391923168649408078648147503973258475⟩,⟨104079515764957922256786610465427202,104248490375669114697165753089615213⟩,⟨16981419461466641579519876993996845,17013304189121842576721173113621203⟩,⟨1792491322428728706727641153285050,1796397683377927674930607152578513⟩]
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
end MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P088


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P089
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨4,by decide⟩,⟨4,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨96440563360436458893368045729071820422,96440563360436458893368045729071820423⟩,⟨260389521073178439012093723468493915139,260389521073178439012093723468493915143⟩,⟨213230085589925010613236749106977794952,213326526153285447072130117152706866776⟩,⟨192881126720872917786736091458143640844,192881126720872917786736091458143640846⟩⟩
def K : DyadicBox := ⟨450824211874009790760778325183905510756,451121180286702693914409597694128719716⟩
def obs : Array DyadicBox := #[⟨2085336270880278111565939781182412203,2087582149463477508855642403853834920⟩,⟨1437979558041660563933002754120509592,1439914761582559875740391558988044903⟩,⟨939359902408894085733120724098198914,940730858433465925438300821751568001⟩,⟨423529353185981310981299040925049697,424178493085771017057406408636413582⟩,⟨108250691181690002759175071488632929,108437823428274435819180168846478147⟩,⟨16436863999717236161830275190372084,16470185585359072516885326726764053⟩,⟨1588641001842029854314733508873202,1592437688444899034404142843160566⟩]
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
end MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P089


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P090
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨4,by decide⟩,⟨5,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨82605226901457929869814650477386834423,82605226901457929869814650477386834424⟩,⟨223034112633936410648499556288944452942,223034112633936410648499556288944452945⟩,⟨182640156679123482942160192205502290909,182722761906024940872030006855979677746⟩,⟨165210453802915859739629300954773668846,165210453802915859739629300954773668848⟩⟩
def K : DyadicBox := ⟨427856146262619376107761864287729682497,428117729929208009868591601418299798313⟩
def obs : Array DyadicBox := #[⟨1176386907317230237175389613512514562,1177581997548243641135033753182587287⟩,⟨1134272454108099677187175081692501266,1135622203636874157013031715289796177⟩,⟨849344693167598378692494740586942922,850452421372490092369134522069487962⟩,⟨387751376963238363269847610946099086,388304065928964499210883929533816109⟩,⟨103621873310781361652643687292271950,103788947054430255387850214142736784⟩,⟨17024589832138304411689135356097928,17056301710370093259260695288652423⟩,⟨1811629030878145381736155092163005,1815540970613312179152249282739965⟩]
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
end MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P090


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P091
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨4,by decide⟩,⟨5,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨97544261468450668434324847574725748111,97544261468450668434324847574725748112⟩,⟨263369505964816804772677088451759519899,263369505964816804772677088451759519903⟩,⟨215670362106744427908292237987718629073,215767906368212878576726562835293354824⟩,⟨195088522936901336868649695149451496222,195088522936901336868649695149451496224⟩⟩
def K : DyadicBox := ⟨452866305476838658000700674914201233987,453166472096477891720459356731860683563⟩
def obs : Array DyadicBox := #[⟨2170219641217414651469707666258348296,2172569206415230345337317183139041056⟩,⟨1457888850177590888189546254793391269,1459871505342400451478456927079171593⟩,⟨942324286367994647070310933307563671,943711935836651010115300123264145660⟩,⟨425692194875516482544600328342182137,426347453549579774438796919388117750⟩,⟨108581376183875208987020950748674710,108769825075876166240156559054277345⟩,⟨16395310835908929520746611601917726,16428728313826601443127558189231023⟩,⟨1573173905017020846895935498624017,1576959793135312314118089616240920⟩]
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
end MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P091
