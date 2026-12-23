import MathProofs.SequentialNarrowCurvatureReplayW47
import MathProofs.SequentialNarrowObsCacheN5W40Certified



open Set
namespace MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P124
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1800 1000).hull (ratio 1890 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : NarrowCurvTimeW47 := (⟨6,by decide⟩,⟨2,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨238694732087297269172613811384814003335,238694732087297269172613811384814003336⟩,⟨429650517757135084510704860492665206002,451133043644991838736240103517298466306⟩,⟨527754052645014262140649136971823761373,527992747377101559409821750783208575380⟩,⟨259679912255484588448118181167540819948,259797361333845277995132255424061643483⟩⟩
def K : DyadicBox := ⟨2466574453891946008458726476547909810697,2470447631514250502128329816454554924396⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-121198613113226976620724847559189248,-114995179827745211667841232994533341⟩
def obs : Array DyadicBox := #[⟨-2368079123183785925800183486073496556,-2120846279404201883291963466728907750⟩,⟨-6472870449755722163415011925318053701,-6206331891803466802752010224095219404⟩,⟨-4923045246609934044907367080067389372,-4715414294186860155396624893398158956⟩,⟨-1463826403901961755641617103787190672,-1405729235667360637402424788074744420⟩,⟨-124992069627756984702722302935616791,-118672756622692390186236473142130729⟩]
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
end MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P124



open Set
namespace MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P125
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1800 1000).hull (ratio 1890 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : NarrowCurvTimeW47 := (⟨6,by decide⟩,⟨2,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨252824242354058289163371732683295635434,252824242354058289163371732683295635435⟩,⟨455083636237304920494069118829932143780,477837818049170166518772574771428750973⟩,⟨558994399844822877340214900962766649944,559247224087176935629378272695449945583⟩,⟨308578736143609275382181296744230761215,308718301379314209473263242152075279885⟩⟩
def K : DyadicBox := ⟨2856025609402474995244531481613565232722,2860889772946533685031632803296497301097⟩
def mask : ℕ := 1267650600228229401130221174783
def R : DyadicBox := ⟨-141819554750390406073621107068160811,-130756545457740006248451642740029228⟩
def obs : Array DyadicBox := #[⟨-2965327595679315693577243374457389890,-2647649156922675075312380437756118958⟩,⟨-7532991240250650718229242740808852770,-6813270575594162994003214579017857557⟩,⟨-5507456366327408779457045504707999703,-5227258687972146596721035540287984250⟩,⟨-1796905692275219463984552265191251911,-1721638077769503767794114317212397141⟩,⟨-162286603538053466617622714092863955,-153746216648638530346133134308973690⟩]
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
end MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P125



open Set
namespace MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P126
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1800 1000).hull (ratio 1890 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : NarrowCurvTimeW47 := (⟨6,by decide⟩,⟨3,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨236101763187031605147071972963054251190,236101763187031605147071972963054251191⟩,⟨424983173736656889264729551333497652141,446232332423489733727966028900172534752⟩,⟨522020998406526878980176132221312949380,522257100169713910585323204194276003635⟩,⟨251308711627104760873018149768272534944,251422374545072696088247918266584734199⟩⟩
def K : DyadicBox := ⟨2403298801317398938918485924455719734142,2407016021881999140090716759933851044728⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-109187733864657523445710922227593962,-103642857693059915916175430810823569⟩
def obs : Array DyadicBox := #[⟨-2273492472081406803110702387191153104,-2035498597854728478281492178737991914⟩,⟨-6321884952131896952166788551398645461,-6056882733024664603732588015818755787⟩,⟨-4804723853604117596733256038667416064,-4609548606985646459878092230939351176⟩,⟨-1405264345921338546869302769354095008,-1351486952312740460408620147627742417⟩,⟨-119074576334732505267169836457361854,-113116080660622865862029554687412476⟩]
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
end MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P126



open Set
namespace MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P127
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1800 1000).hull (ratio 1890 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : NarrowCurvTimeW47 := (⟨6,by decide⟩,⟨3,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨255417211254323953188913571105055387579,255417211254323953188913571105055387580⟩,⟨459750980257783115740044427989099697641,482738529270672271527046649388554682527⟩,⟨564727454083310260500687905713277461937,564982871294564584453876819284382517328⟩,⟨318170806616193697879926344857658882986,318314710192229968209134814484460176021⟩⟩
def K : DyadicBox := ⟨2936591801070423292002048624061014189445,2941667218274113210610097689923604449987⟩
def mask : ℕ := 1267650600228229401130204233727
def R : DyadicBox := ⟨-135538623833730338274410763024329292,-123398516902379487854072451628901889⟩
def obs : Array DyadicBox := #[⟨-3136652990890120765566299793176830839,-2713002291142984582546748483948218749⟩,⟨-7756006409715663889243452855016829346,-6904954241116424592998438647541117862⟩,⟨-5601156499797134456293198114579151450,-5307197782702692778918098405394335894⟩,⟨-1862280230337351849193606734372739104,-1780549509414329909749561025216217504⟩,⟨-170143169309232255226349915743637229,-161152196008814186810133306401174794⟩]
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
end MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P127
