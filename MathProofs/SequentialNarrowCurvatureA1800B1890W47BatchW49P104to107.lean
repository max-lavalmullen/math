import MathProofs.SequentialNarrowCurvatureReplayW47
import MathProofs.SequentialNarrowObsCacheN5W40Certified



open Set
namespace MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P104
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1800 1000).hull (ratio 1890 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : NarrowCurvTimeW47 := (⟨5,by decide⟩,⟨2,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨200885580207192995454461077225728646506,200885580207192995454461077225728646507⟩,⟨361594044372947391818029939006311563710,379673746591594761408931435956627141899⟩,⟨444158017838103712949813441746086037424,444358903418310905945267902823311766074⟩,⟨154794720289766983301591214937098436950,154864731470359369996888180660724442582⟩⟩
def K : DyadicBox := ⟨1736713677509121130465734138410134219056,1738888722653098252422619971902964672755⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-74590444110782594477886229699789800,-71209561896030443902825513850199250⟩
def obs : Array DyadicBox := #[⟨-1299542870394812677917819093116910398,-1166288425856605052958023879156774309⟩,⟨-4249918219407783559982616437950200797,-4066711367093265639103500496808420924⟩,⟨-3074479732849291936244385185539245753,-3004555204984857136353810377538533066⟩,⟨-764203771491710915801580847821587283,-724761706001067267851002324481473851⟩,⟨-60586975176009521589013459171858712,-58142197275889604765516521320772858⟩]
def chunk (j : Fin 5) : DyadicBox := obs[j.val]?.getD (integer 0)
theorem aff : fixedAffineDataW43 A B (narrowCurvTimeBoxW47 p) = T := by decide +kernel
theorem coeff : narrowCurvCoeffW47 B W p = some K := by decide +kernel

theorem chunk00 :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) 0 =
      some (chunk 0) := by decide +kernel

theorem chunk01 :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) 1 =
      some (chunk 1) := by decide +kernel

theorem chunk02 :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) 2 =
      some (chunk 2) := by decide +kernel

theorem chunk03 :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) 3 =
      some (chunk 3) := by decide +kernel

theorem chunk04 :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) 4 =
      some (chunk 4) := by decide +kernel

theorem chunks (j : Fin 5) :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) j =
      some (chunk j) := by
  fin_cases j
  · exact chunk00
  · exact chunk01
  · exact chunk02
  · exact chunk03
  · exact chunk04

theorem cert :
    narrowCurvHybridRowW47 B W K (fixedAffineDataW43 A B (narrowCurvTimeBoxW47 p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) p = some R := by
  rw [aff,narrowCurvHybridRow_from_chunks_w47 _ _ _ _ _ _ _ _ chunks]
  decide +kernel
#print axioms cert
end MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P104



open Set
namespace MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P105
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1800 1000).hull (ratio 1890 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : NarrowCurvTimeW47 := (⟨5,by decide⟩,⟨2,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨215015090473954015445218998524210278606,215015090473954015445218998524210278607⟩,⟨387027162853117227801394197343578501490,406378520995773089191463907210757426568⟩,⟨475398365037912328149379205737028925997,475613380128386282164824424735553136279⟩,⟨189808945422421174591402879851147094410,189894792978017023155216268761075247782⟩⟩
def K : DyadicBox := ⟨1966079324251644915655545586665122121582,1968762574815633460796681083612040505955⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-91214049180028912954280854423784112,-86918981010477560377859703617251882⟩
def obs : Array DyadicBox := #[⟨-1631222638280960091488326276139990549,-1460147306361851348032483342737300820⟩,⟨-5083614315802136975678451591077514501,-4858328732002370640006121673584034021⟩,⟨-3774794595874683167917960107473705861,-3665100241025589102464733857701498612⟩,⟨-985120914660814111499251488199364210,-950664267866195689720153055667089914⟩,⟨-79771393327209258432052374339947115,-76206295331832377329812946287972006⟩]
def chunk (j : Fin 5) : DyadicBox := obs[j.val]?.getD (integer 0)
theorem aff : fixedAffineDataW43 A B (narrowCurvTimeBoxW47 p) = T := by decide +kernel
theorem coeff : narrowCurvCoeffW47 B W p = some K := by decide +kernel

theorem chunk00 :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) 0 =
      some (chunk 0) := by decide +kernel

theorem chunk01 :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) 1 =
      some (chunk 1) := by decide +kernel

theorem chunk02 :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) 2 =
      some (chunk 2) := by decide +kernel

theorem chunk03 :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) 3 =
      some (chunk 3) := by decide +kernel

theorem chunk04 :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) 4 =
      some (chunk 4) := by decide +kernel

theorem chunks (j : Fin 5) :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) j =
      some (chunk j) := by
  fin_cases j
  · exact chunk00
  · exact chunk01
  · exact chunk02
  · exact chunk03
  · exact chunk04

theorem cert :
    narrowCurvHybridRowW47 B W K (fixedAffineDataW43 A B (narrowCurvTimeBoxW47 p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) p = some R := by
  rw [aff,narrowCurvHybridRow_from_chunks_w47 _ _ _ _ _ _ _ _ chunks]
  decide +kernel
#print axioms cert
end MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P105



open Set
namespace MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P106
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1800 1000).hull (ratio 1890 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : NarrowCurvTimeW47 := (⟨5,by decide⟩,⟨3,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨198292611306927331428919238803968894362,198292611306927331428919238803968894363⟩,⟨356926700352469196572054629847144009851,374773035370092656400657361339501210347⟩,⟨438424963599616329789340436995575225434,438623256210923257120769356234379194332⟩,⟨148877630702442733248207346756626080945,148944965677884814990969991418207549103⟩⟩
def K : DyadicBox := ⟨1699179654651810485035958948232827669517,1701274060662434364395058525789379165299⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-66383616379823782647976993268677179,-63461189653466174236164586514013439⟩
def obs : Array DyadicBox := #[⟨-1245134213262669518814953173341078208,-1118263974918101498677940183391902508⟩,⟨-4098250229948283629921336357877944123,-3923193870168752957820425945574668860⟩,⟨-2951014889686411233552335902967590740,-2884056674119465887321095099268669259⟩,⟨-721751087669432373194152848196766457,-693455745526875790579985661715337186⟩,⟨-57563978097784015951186299546966461,-55289164285399570735941182033295007⟩]
def chunk (j : Fin 5) : DyadicBox := obs[j.val]?.getD (integer 0)
theorem aff : fixedAffineDataW43 A B (narrowCurvTimeBoxW47 p) = T := by decide +kernel
theorem coeff : narrowCurvCoeffW47 B W p = some K := by decide +kernel

theorem chunk00 :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) 0 =
      some (chunk 0) := by decide +kernel

theorem chunk01 :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) 1 =
      some (chunk 1) := by decide +kernel

theorem chunk02 :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) 2 =
      some (chunk 2) := by decide +kernel

theorem chunk03 :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) 3 =
      some (chunk 3) := by decide +kernel

theorem chunk04 :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) 4 =
      some (chunk 4) := by decide +kernel

theorem chunks (j : Fin 5) :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) j =
      some (chunk j) := by
  fin_cases j
  · exact chunk00
  · exact chunk01
  · exact chunk02
  · exact chunk03
  · exact chunk04

theorem cert :
    narrowCurvHybridRowW47 B W K (fixedAffineDataW43 A B (narrowCurvTimeBoxW47 p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) p = some R := by
  rw [aff,narrowCurvHybridRow_from_chunks_w47 _ _ _ _ _ _ _ _ chunks]
  decide +kernel
#print axioms cert
end MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P106



open Set
namespace MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P107
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1800 1000).hull (ratio 1890 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : NarrowCurvTimeW47 := (⟨5,by decide⟩,⟨3,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨217608059374219679470760836945970030750,217608059374219679470760836945970030751⟩,⟨391694506873595423047369506502746055349,411279232217275194199737981827883358120⟩,⟨481131419276399711309852210487539737988,481349027335773930989322971324485708022⟩,⟨196759078724072389579332531405139312292,196848069713997343170277503151591207059⟩⟩
def K : DyadicBox := ⟨2013191029086680933414664001961541140803,2015981767777967322778863683054307686476⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-87477412886803169854879011604312706,-83307972815260881292715364127733026⟩
def obs : Array DyadicBox := #[⟨-1699563714533596132156844340814656308,-1520972715614936418888556868230711413⟩,⟨-5236847644342624044723941285475377026,-5004708145899300427307363437754462197⟩,⟨-3904751951298231879601470442380951140,-3786221688223794432256029515903909196⟩,⟨-1031929182785043391792973258111029801,-995095519580373744669861453829075588⟩,⟨-83849658660890463093601713562625904,-80039782496150235816592864516220754⟩]
def chunk (j : Fin 5) : DyadicBox := obs[j.val]?.getD (integer 0)
theorem aff : fixedAffineDataW43 A B (narrowCurvTimeBoxW47 p) = T := by decide +kernel
theorem coeff : narrowCurvCoeffW47 B W p = some K := by decide +kernel

theorem chunk00 :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) 0 =
      some (chunk 0) := by decide +kernel

theorem chunk01 :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) 1 =
      some (chunk 1) := by decide +kernel

theorem chunk02 :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) 2 =
      some (chunk 2) := by decide +kernel

theorem chunk03 :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) 3 =
      some (chunk 3) := by decide +kernel

theorem chunk04 :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) 4 =
      some (chunk 4) := by decide +kernel

theorem chunks (j : Fin 5) :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) j =
      some (chunk j) := by
  fin_cases j
  · exact chunk00
  · exact chunk01
  · exact chunk02
  · exact chunk03
  · exact chunk04

theorem cert :
    narrowCurvHybridRowW47 B W K (fixedAffineDataW43 A B (narrowCurvTimeBoxW47 p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) p = some R := by
  rw [aff,narrowCurvHybridRow_from_chunks_w47 _ _ _ _ _ _ _ _ chunks]
  decide +kernel
#print axioms cert
end MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P107
