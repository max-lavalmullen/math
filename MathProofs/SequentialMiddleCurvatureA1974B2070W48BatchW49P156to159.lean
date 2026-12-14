import MathProofs.SequentialMiddleCurvatureReplayW48
import MathProofs.SequentialMiddleObsCacheN5W40Certified



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P156
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1974 1000).hull (ratio 2070 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨7,by decide⟩,⟨8,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨217100584307027712817494442131843000615,217100584307027712817494442131843000616⟩,⟨428556553422072705101734028768258083213,449398209515547365532213495212915011276⟩,⟨480009391902838273039480211553504874359,480226492487145300752297705995636717363⟩,⟨195385724478355426178816864028719522646,195474094322081502807572547820681856223⟩⟩
def K : DyadicBox := ⟨2003837925018866387163466972038566441850,2006607243759762540946579773169178476090⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-21571354552472221061853224938423901,-20529189373927717361537172892162092⟩
def obs : Array DyadicBox := #[⟨-1744149203809465508722029885363809776,-1558362171151353810174617849728354336⟩,⟨-5105149605605836218842295102426997509,-4890626983072568945549536207421206930⟩,⟨-3719310399724804250038865745559643596,-3595949732252655056004937261202152240⟩,⟨-1030083571911512526178083150444765928,-992931899024647128379088658787484107⟩,⟨-89806921731412544251325107408850483,-85928756703703127541679412491344492⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P156



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P157
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1974 1000).hull (ratio 2070 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨7,by decide⟩,⟨8,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨246920825130615646450743658911477287733,246920825130615646450743658911477287734⟩,⟨487421708807835286093767982691256165984,511126108020374388153039373946757985610⟩,⟨545941944363791194302594229853276283177,546188865188921809949044973512187760468⟩,⟨287463700098024310793200687262569264360,287593715340040604013821764009408961005⟩⟩
def K : DyadicBox := ⟨2683588866467049916758179881886160714749,2688007887291233355077092781154749470716⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-30247282808360717531020851211131899,-28713601195158131825348721650384411⟩
def obs : Array DyadicBox := #[⟨-2826823094834179501354308909470687490,-2527558140765128765655942892983357266⟩,⟨-6893460608964582615736405778179017738,-6676880022705573934172371514065946050⟩,⟨-4891696800180733839834847637366499649,-4652788882297339505546222923678910855⟩,⟨-1618988469665804537961089995552452972,-1550072264825670321831689580111767983⟩,⟨-158607084525783453179863138611420361,-151247011522723272174054730916569192⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P157



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P158
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1974 1000).hull (ratio 2070 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨7,by decide⟩,⟨9,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨216649606973931675129761381538352398783,216649606973931675129761381538352398784⟩,⟨427666324166541126706148967156707635197,448464686436038567518606059784389465483⟩,⟨479012281019362933711902414581297153709,479228930626336865387032175962835506111⟩,⟨194170643155988703202413916673584045193,194258463437832207817159467970134739025⟩⟩
def K : DyadicBox := ⟨1995580792494560859616852724713478060499,1998331234114172958530690746385358592081⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-9303878563944276269852505655180542,-8855157075851077653145401274736067⟩
def obs : Array DyadicBox := #[⟨-1731196772767256750887782865285899621,-1546825829985435298081185900384823171⟩,⟨-5078922819206424396141329982800731550,-4865196365496679353108794193580631617⟩,⟨-3699372731675185377805891523895772995,-3577515227233316455996487354277094659⟩,⟨-1022092311863803010187803774666320272,-985427056242385356760683963069983098⟩,⟨-89015196753946188610533112969316303,-85179537658121046627569830395617894⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P158



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P159
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1974 1000).hull (ratio 2070 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨7,by decide⟩,⟨9,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨247371802463711684138476719504967889565,247371802463711684138476719504967889566⟩,⟨488311938063366864489353044302806614001,512059631099883186166646809375283531402⟩,⟨546939055247266533630172026825484003828,547186427049730245314310503544988971721⟩,⟨289041653654170460237032756833095201339,289172382579387181385941410273544362451⟩⟩
def K : DyadicBox := ⟨2696246298933532512771782193821335585060,2700697660530152406810888712975474426828⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-13181536634476403589507359265106912,-12512933082435378774613224061252612⟩
def obs : Array DyadicBox := #[⟨-2847069231346345934499182788541948899,-2545714320992061527223160880492919845⟩,⟨-6921914410764596876290587392475587632,-6706273317231128928721329397774868675⟩,⟨-4906118110711248451043017898369931329,-4665394906371721653197137361272872708⟩,⟨-1628784165996249167291734543496601965,-1558833744688985939605429235427353394⟩,⟨-159931977217693951598242126690299072,-152511781438891801419070890658618346⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P159
