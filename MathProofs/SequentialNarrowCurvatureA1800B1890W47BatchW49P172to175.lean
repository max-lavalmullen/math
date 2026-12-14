import MathProofs.SequentialNarrowCurvatureReplayW47
import MathProofs.SequentialNarrowObsCacheN5W40Certified



open Set
namespace MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P172
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1800 1000).hull (ratio 1890 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : NarrowCurvTimeW47 := (⟨8,by decide⟩,⟨6,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨305514640464486601754830434216347903102,305514640464486601754830434216347903103⟩,⟨549926352836075883158694781589426225582,577422670477879677316629520668897536865⟩,⟨675492870066979876479930090052345213758,675798384707444363081684920486561561665⟩,⟨544510091311878973201787631443677788018,544756364532734639856333894506293653150⟩⟩
def K : DyadicBox := ⟨5314506169791296157248085246373417431253,5326549427129643968706068422308261140382⟩
def mask : ℕ := 1267650600227869112796369122815
def R : DyadicBox := ⟨-129745786634452673841824992819603259,-117154547499404341815572123395057921⟩
def obs : Array DyadicBox := #[⟨-6849121381403927998554265661914942408,-5676225759893996920728697165396436005⟩,⟨-11444477688498257806154638237481645024,-10684610686525955790248734795255821536⟩,⟨-6310778958070233569014241891375089440,-5801654440353732875755024998037833887⟩,⟨-3034815850645159407437574995342004619,-2784954075986768038088880575500127235⟩,⟨-404940836584142009271924851193474908,-375133887745075639786076253459374856⟩]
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
end MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P172



open Set
namespace MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P173
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1800 1000).hull (ratio 1890 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : NarrowCurvTimeW47 := (⟨8,by decide⟩,⟨6,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨337240941497286051453766046488103162981,337240941497286051453766046488103162982⟩,⟨607033694695114892616778883678585693365,637385379429870637247617827862514978037⟩,⟨745639721650499459764276728785196093350,745976962591996745815730494831684196517⟩,⟨732370313330764335883160243841017291494,732701552730733021697670944991555969612⟩⟩
def K : DyadicBox := ⟨8173532426999330512960427902805792888102,8195245729313571052725419492019461590024⟩
def mask : ℕ := 1267650600228229049652982306815
def R : DyadicBox := ⟨-165608477441086637289560123789658742,-146295647706606523966446779757780857⟩
def obs : Array DyadicBox := #[⟨-10355204821601627233340289204247386274,-8536371533693408410547188608583697033⟩,⟨-15589721049396471240209805955213721942,-14330785300322789913658519747895249047⟩,⟨-5910539284981951816296983586739536653,-5290731004132539431530322855847779089⟩,⟨-3292321341112917367189456037704200026,-2899658520083670381522062804607359966⟩,⟨-647953555894771122715035850765294903,-563787628441541558607012084383665937⟩]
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
end MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P173



open Set
namespace MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P174
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1800 1000).hull (ratio 1890 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : NarrowCurvTimeW47 := (⟨8,by decide⟩,⟨7,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨304132385956879093573301673055921921534,304132385956879093573301673055921921535⟩,⟨547438294722382368431943011500659458760,574810209458501486853540162075692431702⟩,⟨672436705350659675890569999126643368511,672740837736616554984143300799699290436⟩,⟨537152819609167507685178373135391419263,537395765253495489371150864484615929187⟩⟩
def K : DyadicBox := ⟨5220805859335358982557206117904204309362,5232552566011308207364275378309563831667⟩
def mask : ℕ := 1267650600227941170390407050751
def R : DyadicBox := ⟨-96530137096736716552936269646981274,-87366235342136460931810128469997345⟩
def obs : Array DyadicBox := #[⟨-6715173049087394595120409324174270797,-5568336247772941270045418879085897384⟩,⟨-11298923237721098486019702904342363433,-10561613328475587272470704024148346636⟩,⟨-6304106156746906704408078316467653051,-5827097462175089680794260448477790345⟩,⟨-3009773004076982517433768880968763539,-2768264279424315905454969826654870662⟩,⟨-396385155332128108949380529496536814,-367090765052840617658589600817587628⟩]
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
end MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P174



open Set
namespace MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P175
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1800 1000).hull (ratio 1890 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : NarrowCurvTimeW47 := (⟨8,by decide⟩,⟨7,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨338623196004893559635294807648529144549,338623196004893559635294807648529144550⟩,⟨609521752808808407343530653767352460187,639997840449248827710707186455720083200⟩,⟨748695886366819660353636819710897938597,749034509562824553913272114518546467745⟩,⟨741412605626648148923300771713616619180,741747934711056402269715652207381258098⟩⟩
def K : DyadicBox := ⟨8336317687041785536419040561599305991337,8358612571775388641070171796059175175518⟩
def mask : ℕ := 1267650600228229049652982306815
def R : DyadicBox := ⟨-125986094001331764659937948981181158,-111150103389968509643774979186375831⟩
def obs : Array DyadicBox := #[⟨-10530228322169433042556189402188494735,-8670459203977180726200275857935039542⟩,⟨-15819189387329997492563842658356758460,-14523960686042383556137634026736614854⟩,⟨-5885657401835687566192477869915601398,-5266095279709245258967812761404968106⟩,⟨-3289999125712123075161392730633080524,-2890595544596223613499623696709076081⟩,⟨-659313417468850092675285958314639097,-572241309428074816583866518002690086⟩]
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
end MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P175
