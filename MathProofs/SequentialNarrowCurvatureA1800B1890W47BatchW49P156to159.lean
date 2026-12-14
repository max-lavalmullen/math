import MathProofs.SequentialNarrowCurvatureReplayW47
import MathProofs.SequentialNarrowObsCacheN5W40Certified



open Set
namespace MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P156
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1800 1000).hull (ratio 1890 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : NarrowCurvTimeW47 := (⟨7,by decide⟩,⟨8,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨265345158597478315665826540383363667418,265345158597478315665826540383363667419⟩,⟨477621285475460968198487772690054601351,501502349749234016608412161324557331423⟩,⟨586678145659024555937142480787617068661,586943490817622034252808307328000432332⟩,⟨356733057998204488674904315531173778660,356894402664870343260465104457239438450⟩⟩
def K : DyadicBox := ⟨3275221707835320572996388664808859755070,3281206372042010489795125787752663462932⟩
def mask : ℕ := 1267650600228229401221817260031
def R : DyadicBox := ⟨-45734101267515420159563322229635118,-41633444014785243895602669893113899⟩
def obs : Array DyadicBox := #[⟨-3770745697683815972416111806435415249,-3075206831993157665073019989439173862⟩,⟨-8275189676091248591818869994720235621,-7611955580218384650573473078782590418⟩,⟨-5912557716672052902447969314396702628,-5566695470170686338836058005114309790⟩,⟨-2113534721740332695774399465553206800,-2011015883110887214019373981214970474⟩,⟨-203460683230810658648940089413629497,-192653369647144881711133907962452988⟩]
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
end MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P156



open Set
namespace MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P157
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1800 1000).hull (ratio 1890 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : NarrowCurvTimeW47 := (⟨7,by decide⟩,⟨8,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨301792119604085790106464472002916685008,301792119604085790106464472002916685009⟩,⟨543225815287354422191636049605250033013,570387106051722143301217852085512534668⟩,⟨667262376444633681925392947598448790552,667564168564237767715499412070451707241⟩,⟨524847990165254262915980953013003691178,525085370531679072623315182299757650343⟩⟩
def K : DyadicBox := ⟨5066846440933458611607724778012433831984,5078109211319691710599391052584157566212⟩
def mask : ℕ := 1267650600228229401314167092735
def R : DyadicBox := ⟨-61481968347272120449892710002523064,-55587742142684623021851354976971344⟩
def obs : Array DyadicBox := #[⟨-6492732629600054873628692894696538285,-5388777206350532027250245317525676030⟩,⟨-11097812102366578455792987952364953394,-10321925575686731864478902606535361559⟩,⟨-6310723778318069355273463989342634324,-5848066678423922908117642239377564647⟩,⟨-2978197928851756248224198025861090189,-2727708052442971530736782301660823023⟩,⟨-377589179145025496895021289652781707,-357466394676836611019471198855379694⟩]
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
end MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P157



open Set
namespace MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P158
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1800 1000).hull (ratio 1890 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : NarrowCurvTimeW47 := (⟨7,by decide⟩,⟨9,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨264793964079249825158597244102430709624,264793964079249825158597244102430709625⟩,⟨476629135342649685285475039384375277322,500460592109782169549748791353594041192⟩,⟨585459454579221363425658506710474298978,585724248543300613250817103954576729691⟩,⟨354514576187408729715244064598820801310,354674917470171013175088136993483316382⟩⟩
def K : DyadicBox := ⟨3255081436654133010936949044690571806041,3261011100088800333018647076204825643803⟩
def mask : ℕ := 1267650600228229401153097783295
def R : DyadicBox := ⟨-19763061599812528814923188432204920,-17956782461369626225762611729917910⟩
def obs : Array DyadicBox := #[⟨-3738102028481814035466750350277317428,-3048732640528116313667673241494987802⟩,⟨-8259992182683297393277764379594904577,-7558029215727136599270198683338439984⟩,⟨-5897368939643419995763842539374309594,-5554311526826898089801797796116840091⟩,⟨-2099215173902481326755973843804197564,-1998446696799104572083102959950902110⟩,⟨-201470455421107905421333429115816226,-190766811180612377317608380212882660⟩]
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
end MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P158



open Set
namespace MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P159
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1800 1000).hull (ratio 1890 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : NarrowCurvTimeW47 := (⟨7,by decide⟩,⟨9,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨302343314122314280613693768283849642802,302343314122314280613693768283849642803⟩,⟨544217965420165705104648782910929357042,571428863691173990359881222056475824898⟩,⟨668481067524436874436876921675591560235,668783410838559188717490615443875409881⟩,⟨527729000018794077606982989499107973914,527967683419978516357596731240174960796⟩⟩
def K : DyadicBox := ⟨5102587944025971077097741073306758538896,5113962685884658685320044712483938555320⟩
def mask : ℕ := 1267650600228229401314167092735
def R : DyadicBox := ⟨-26788903378143853441578415843365618,-24210076491634128623096160103523104⟩
def obs : Array DyadicBox := #[⟨-6544630775903732104048897310958250973,-5430713718311862492426390323762147135⟩,⟨-11153679670530085661277803497157223474,-10369284587079213782249114990133141948⟩,⟨-6307825784226883406201866043302171305,-5845004869588215234965498721123365415⟩,⟨-2988980333836740503444508844794594687,-2734978072303696051614544884330846446⟩,⟨-380838094608080442986293555921229656,-360634184895804549415789323354506562⟩]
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
end MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P159
