import MathProofs.SequentialMiddleCurvatureReplayW48
import MathProofs.SequentialMiddleObsCacheN5W40Certified



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P112
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1974 1000).hull (ratio 2070 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨5,by decide⟩,⟨6,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨157162242128869456854850007786529681232,157162242128869456854850007786529681233⟩,⟨310238265962388307831473915370609590751,325325841206759775689539516118116440153⟩,⟨347485717346930369106073367216017125203,347642879589059238562928217223803654888⟩,⟨74123258094646259828836539869031331545,74156782860858221049926018177429807956⟩⟩
def K : DyadicBox := ⟨1247986628639216440235335450127113069499,1249176044344394706653763222523258814128⟩
def mask : ℕ := 1267650600228229260759214850047
def R : DyadicBox := ⟨-15526212246858234354947493534526658,-14963655908455439428425610490027601⟩
def obs : Array DyadicBox := #[⟨-569164463263879359141379475303076973,-518404792868279923390513924914263586⟩,⟨-1915604881683890029605645907509047023,-1848622857306999229891117014602429270⟩,⟨-1296053412890981469681444741779877993,-1269791767151121631287769140909833355⟩,⟨-295379633736571361316491869104735997,-291437552068912196486214332165715257⟩,⟨-25503114232213076805046028700358583,-24832737924694427482993583774574330⟩]
def chunk (j : Fin 5) : DyadicBox := obs[j.val]?.getD (integer 0)
theorem aff : fixedAffineDataW43 A B (middleCurvTimeBoxW48 p) = T := by decide +kernel
theorem coeff : middleCurvCoeffW48 B W p = some K := by decide +kernel

theorem chunk00 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 0 =
      some (chunk 0) := by decide +kernel

theorem chunk01 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 1 =
      some (chunk 1) := by decide +kernel

theorem chunk02 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 2 =
      some (chunk 2) := by decide +kernel

theorem chunk03 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 3 =
      some (chunk 3) := by decide +kernel

theorem chunk04 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 4 =
      some (chunk 4) := by decide +kernel

theorem chunks (j : Fin 5) :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) j =
      some (chunk j) := by
  fin_cases j
  · exact chunk00
  · exact chunk01
  · exact chunk02
  · exact chunk03
  · exact chunk04

theorem cert :
    middleCurvHybridRowW48 B W K (fixedAffineDataW43 A B (middleCurvTimeBoxW48 p))
      MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) p = some R := by
  rw [aff,middleCurvHybridRow_from_chunks_w48 _ _ _ _ _ _ _ _ chunks]
  decide +kernel
#print axioms cert
end MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P112



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P113
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1974 1000).hull (ratio 2070 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨5,by decide⟩,⟨6,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨183120124792069006608524599645238530223,183120124792069006608524599645238530224⟩,⟨361479126339544219045227559699700858660,379058658319582843679645921265643757564⟩,⟨404878595915264573611447889815622390322,405061716040056642618056414415267628856⟩,⟨117251411480112993074720496378879265862,117304442421533216047617249204016705608⟩⟩
def K : DyadicBox := ⟨1503789058359266349106666046918976831202,1505476224489987182309451229359834877223⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-26393174265933159003173022796856980,-25295750813521148563943384092647135⟩
def obs : Array DyadicBox := #[⟨-969160688351133811677121753491525917,-872174986439428676130604232299763207⟩,⟨-3189420199969918869148518368790764796,-3060116714246357118916242972816855835⟩,⟨-2232675680317310818202322888636436198,-2183659559139330070898875530299916150⟩,⟨-536195437306547497240509241133301341,-523124808226220360043671093845253210⟩,⟨-45081054990273429213694590935298777,-43540318720675712487522879860164966⟩]
def chunk (j : Fin 5) : DyadicBox := obs[j.val]?.getD (integer 0)
theorem aff : fixedAffineDataW43 A B (middleCurvTimeBoxW48 p) = T := by decide +kernel
theorem coeff : middleCurvCoeffW48 B W p = some K := by decide +kernel

theorem chunk00 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 0 =
      some (chunk 0) := by decide +kernel

theorem chunk01 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 1 =
      some (chunk 1) := by decide +kernel

theorem chunk02 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 2 =
      some (chunk 2) := by decide +kernel

theorem chunk03 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 3 =
      some (chunk 3) := by decide +kernel

theorem chunk04 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 4 =
      some (chunk 4) := by decide +kernel

theorem chunks (j : Fin 5) :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) j =
      some (chunk j) := by
  fin_cases j
  · exact chunk00
  · exact chunk01
  · exact chunk02
  · exact chunk03
  · exact chunk04

theorem cert :
    middleCurvHybridRowW48 B W K (fixedAffineDataW43 A B (middleCurvTimeBoxW48 p))
      MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) p = some R := by
  rw [aff,middleCurvHybridRow_from_chunks_w48 _ _ _ _ _ _ _ _ chunks]
  decide +kernel
#print axioms cert
end MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P113



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P114
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1974 1000).hull (ratio 2070 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨5,by decide⟩,⟨7,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨156031306622645131979053748655272059948,156031306622645131979053748655272059949⟩,⟨308005799273101490526652099845507046337,322984804708875423196641259716413164095⟩,⟨344985218942668386805687838276806524544,345141250249291031937666892025461796608⟩,⟨72534577984700164932490687927277442984,72567384216262670660637449884729852507⟩⟩
def K : DyadicBox := ⟨1238690403978596578653142351189782637819,1239862572229704822489221321834163442520⟩
def mask : ℕ := 1267650600228229260759214850047
def R : DyadicBox := ⟨-11378886388287124611791371778285414,-10969593207861867779369791454452649⟩
def obs : Array DyadicBox := #[⟨-554482727355183089729970572992470348,-505333853124550876445650821478403768⟩,⟨-1866522390774515743208960464683748334,-1801748280865997055057230147161541880⟩,⟨-1261282069892019631849504840549779517,-1236003088687525932435972263874207707⟩,⟨-287240124047416494958216360112334353,-283411128521826397307907323784130627⟩,⟨-24845094713562122074692149015076501,-24200362690930591734043387321324565⟩]
def chunk (j : Fin 5) : DyadicBox := obs[j.val]?.getD (integer 0)
theorem aff : fixedAffineDataW43 A B (middleCurvTimeBoxW48 p) = T := by decide +kernel
theorem coeff : middleCurvCoeffW48 B W p = some K := by decide +kernel

theorem chunk00 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 0 =
      some (chunk 0) := by decide +kernel

theorem chunk01 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 1 =
      some (chunk 1) := by decide +kernel

theorem chunk02 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 2 =
      some (chunk 2) := by decide +kernel

theorem chunk03 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 3 =
      some (chunk 3) := by decide +kernel

theorem chunk04 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 4 =
      some (chunk 4) := by decide +kernel

theorem chunks (j : Fin 5) :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) j =
      some (chunk j) := by
  fin_cases j
  · exact chunk00
  · exact chunk01
  · exact chunk02
  · exact chunk03
  · exact chunk04

theorem cert :
    middleCurvHybridRowW48 B W K (fixedAffineDataW43 A B (middleCurvTimeBoxW48 p))
      MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) p = some R := by
  rw [aff,middleCurvHybridRow_from_chunks_w48 _ _ _ _ _ _ _ _ chunks]
  decide +kernel
#print axioms cert
end MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P114



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P115
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1974 1000).hull (ratio 2070 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨5,by decide⟩,⟨7,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨184251060298293331484320858776496151507,184251060298293331484320858776496151508⟩,⟨363711593028831036350049375224803403074,381399694817467196172544177667347033622⟩,⟨407379094319526555911833418754832990981,407563345379824849243317739613609487136⟩,⟨119437262232948072581982388919750386834,119491281799765326346153344319533177607⟩⟩
def K : DyadicBox := ⟨1517035653832504494584084747063130208934,1518749733236630396283075884912621816471⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-20269108937288712736938718369953358,-19415675352464739290058163203416030⟩
def obs : Array DyadicBox := #[⟨-989645808004676315003245313643385075,-890237074433281667171782401253392049⟩,⟨-3250072041401090234048653499642879675,-3117675771277003066080871467407009931⟩,⟨-2276624113216001396503401766780034834,-2230616549886650145051211042373243887⟩,⟨-552632444931793177034198062905153853,-532454585069570758318533818465059056⟩,⟨-46165570688715640348990482318604719,-44572062389327118841471613606465508⟩]
def chunk (j : Fin 5) : DyadicBox := obs[j.val]?.getD (integer 0)
theorem aff : fixedAffineDataW43 A B (middleCurvTimeBoxW48 p) = T := by decide +kernel
theorem coeff : middleCurvCoeffW48 B W p = some K := by decide +kernel

theorem chunk00 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 0 =
      some (chunk 0) := by decide +kernel

theorem chunk01 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 1 =
      some (chunk 1) := by decide +kernel

theorem chunk02 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 2 =
      some (chunk 2) := by decide +kernel

theorem chunk03 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 3 =
      some (chunk 3) := by decide +kernel

theorem chunk04 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 4 =
      some (chunk 4) := by decide +kernel

theorem chunks (j : Fin 5) :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) j =
      some (chunk j) := by
  fin_cases j
  · exact chunk00
  · exact chunk01
  · exact chunk02
  · exact chunk03
  · exact chunk04

theorem cert :
    middleCurvHybridRowW48 B W K (fixedAffineDataW43 A B (middleCurvTimeBoxW48 p))
      MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) p = some R := by
  rw [aff,middleCurvHybridRow_from_chunks_w48 _ _ _ _ _ _ _ _ chunks]
  decide +kernel
#print axioms cert
end MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P115
