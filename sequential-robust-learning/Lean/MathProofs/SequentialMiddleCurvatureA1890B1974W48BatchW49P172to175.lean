import MathProofs.SequentialMiddleCurvatureReplayW48
import MathProofs.SequentialMiddleObsCacheN5W40Certified



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P172
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1890 1000).hull (ratio 1974 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨8,by decide⟩,⟨6,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨249966524016398128708497627995193738901,249966524016398128708497627995193738902⟩,⟨472436730390992463259060516910916166522,493433918408369906070574317662512440594⟩,⟨552675984600256262574488255497373356709,552925951124272660703196753125368550452⟩,⟨298232799824462638214953556215207443621,298367685758349776450238474151080445641⟩⟩
def K : DyadicBox := ⟨2770702251569433777117178447220350384540,2775344937034256955735812800431906864622⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-64563009116849405530130156181387906,-61415618096559592866967036581893495⟩
def obs : Array DyadicBox := #[⟨-2897498187883315943769818994903789262,-2621414189018495905291286645819177182⟩,⟨-7096326319267849562042340543344943948,-6879796754801249207241720499847140822⟩,⟨-5180616687142194470425027266954594599,-4942509197798400341540921120703473815⟩,⟨-1721128474538114365084691236517860820,-1627653989366704342214701216800745694⟩,⟨-160647633599770033015255051191292363,-153367285918407994670134339201663879⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P172



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P173
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1890 1000).hull (ratio 1974 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨8,by decide⟩,⟨6,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨275924406679597678462172219853902587893,275924406679597678462172219853902587894⟩,⟨521497128624439612293505495523875891117,544674778785525817284327961991603708504⟩,⟨610068863168590467079862778096978621831,610344787575270064758324950316832524422⟩,⟨401125438330674080284615941217206315172,401306860962212150877236753492745531064⟩⟩
def K : DyadicBox := ⟨3696035316665184700504516534701384218342,3703193890397810419124953512815121772053⟩
def mask : ℕ := 1267650600228229401221656829951
def R : DyadicBox := ⟨-82666727904592965785591266928684471,-76612988589053276739525295186169890⟩
def obs : Array DyadicBox := #[⟨-4464852572961685506558814730802206835,-3807425210098617765458061873220572679⟩,⟨-9005027078009706529973073276033625261,-8526141288168385416826358793643660613⟩,⟨-5812916396908268315360132805913576569,-5478141648684747949288399067293598930⟩,⟨-2301216293177468568221527920998817251,-2183978943831707945807725797288620263⟩,⟨-254834610296052681510617265927362385,-243886613078388987587401782418527184⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P173



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P174
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1890 1000).hull (ratio 1974 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨8,by decide⟩,⟨7,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨248835588510173803832701368863936117618,248835588510173803832701368863936117619⟩,⟨470299262284228489243805587152839262297,491201451719083088765752502137409896181⟩,⟨550175486195994280274102726558162756053,550424321784504454077935427927026692174⟩,⟨294203159650701061684819710004282753295,294336223042673337153695702636577770381⟩⟩
def K : DyadicBox := ⟨2737904703184869420204945167180573943329,2742462884667919181410594270409935694984⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-48012405343681317326200506359866617,-45741838931067690887973998907230983⟩
def obs : Array DyadicBox := #[⟨-2845987690664256192190690940093223852,-2574472888819416533041103192821796041⟩,⟨-7027191008665891525629959144464684202,-6808700546720522697380341301124777181⟩,⟨-5141660082086825014691183827194843805,-4908366424765541109666343232812271027⟩,⟨-1681793973613958748561152527624190372,-1615170309433676189167981851897584850⟩,⟨-157338762381812714976009267518267461,-150216055469322610062792514520334213⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P174



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P175
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1890 1000).hull (ratio 1974 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨8,by decide⟩,⟨7,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨277055342185822003337968478985160209176,277055342185822003337968478985160209177⟩,⟨523634596731203586308760425281952795341,546907245474812634589149777516706252917⟩,⟨612569361572852449380248307036189222487,612846416915038271383586275515174382700⟩,⟨406077978588900451213438213808584910125,406261641175326910033525702824328277349⟩⟩
def K : DyadicBox := ⟨3745151153799390464934829709405321040211,3752449675855841357816835668228440264726⟩
def mask : ℕ := 1267650600228229401221656829951
def R : DyadicBox := ⟨-62823161356094714246185446143168786,-58187640492872162479059704262742349⟩
def obs : Array DyadicBox := #[⟨-4542004972276959160693716393617990649,-3872255650362047528656459018603037860⟩,⟨-9096653371636216532464102561583441492,-8609386029752718642501205818149044717⟩,⟨-5828124132203939749793100604239166480,-5490330696994458108100330112741337862⟩,⟨-2326479041050199597485307427336366431,-2205152175587662137122440857677522872⟩,⟨-259784243615246994644263526728547319,-248697242990010264333556548726192678⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P175
