import MathProofs.SequentialNarrowCurvatureReplayW47
import MathProofs.SequentialNarrowObsCacheN5W40Certified



open Set
namespace MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P144
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1800 1000).hull (ratio 1890 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : NarrowCurvTimeW47 := (⟨7,by decide⟩,⟨2,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨276503883967401542890766545543899360163,276503883967401542890766545543899360164⟩,⟨497706991141322777203379781979018848292,522592340698388916063548771077969790711⟩,⟨611350087451924811331484832197561485320,611626591335892212874375598743105384684⟩,⟨403657997009721768568026564951451629710,403840565077116486690400163578747627744⟩⟩
def K : DyadicBox := ⟨3721095556524367056004356837300416129257,3728325462204053641545371635990444849517⟩
def mask : ℕ := 1267650600228229401496661251583
def R : DyadicBox := ⟨-175826438703532694144134973141011027,-160360101406537091137652833421947392⟩
def obs : Array DyadicBox := #[⟨-4492281616848404901949230813444355843,-3656117846177871978601920661027157493⟩,⟨-8956048983523992537592244121277867708,-8408854305528671056512582127415674083⟩,⟨-6162571796478877018076554475463985263,-5763992023529043199974344832136462224⟩,⟨-2414345640876984633348585766819250380,-2250003487331515765792889878842951873⟩,⟨-247535586292958517215400876354598709,-234620367138805102610483085495493123⟩]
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
end MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P144



open Set
namespace MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P145
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1800 1000).hull (ratio 1890 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : NarrowCurvTimeW47 := (⟨7,by decide⟩,⟨2,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨290633394234162562881524466842380992263,290633394234162562881524466842380992264⟩,⟨523140109621492613186744040316285786072,549297115102567243846081242332100075380⟩,⟨642590434651733426531050596188504373893,642881068045967589093932120655346754889⟩,⟨468755519445895367087049706301223068759,468967530083365242874967865372367900550⟩⟩
def K : DyadicBox := ⟨4406905598343295944223407005171172913691,4416143822777876063472346652478947720296⟩
def mask : ℕ := 1267650600228229401493884630527
def R : DyadicBox := ⟨-197172420957281014936795793758804035,-179125979757802341963576349381799177⟩
def obs : Array DyadicBox := #[⟨-5507402176092179471168368883949094827,-4587969249326518805386193418975474347⟩,⟨-10091918614626379733425818131989236042,-9391038950632391582247995045930566794⟩,⟨-6315624617863253860257391138820226716,-5868778310057604772564939266029509869⟩,⟨-2747629549646073264712511063036492183,-2544035767778420911489802331727903987⟩,⟨-314207265125598381167076374819591106,-298930136939473407011177159047855060⟩]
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
end MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P145



open Set
namespace MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P146
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1800 1000).hull (ratio 1890 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : NarrowCurvTimeW47 := (⟨7,by decide⟩,⟨3,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨273910915067135878865224707122139608019,273910915067135878865224707122139608020⟩,⟨493039647120844581957404472819851294433,517691629476886811055274696460843859158⟩,⟨605617033213437428171011827447050673329,605890944128504564049877052154172812941⟩,⟨392408014655953964718582740351868096305,392585494535943089080734971351574956603⟩⟩
def K : DyadicBox := ⟨3610661948919380693745509069708283563769,3617578677891257163227003556506855092832⟩
def mask : ℕ := 1267650600228229401496692708863
def R : DyadicBox := ⟨-159308378050526981858049425699076290,-145602623477059706991959952613094420⟩
def obs : Array DyadicBox := #[⟨-4314030015060578764561573311940504142,-3513279805109617924061963027396105792⟩,⟨-8778953378816061302453944339469164911,-8229783127738745248974006534301169262⟩,⟨-6114475991693487227971621447288323657,-5727293494176423463293036496582599004⟩,⟨-2331137731496279454652063593011277967,-2207284926254618170239667760349109556⟩,⟨-236636028928769379363542588982107677,-224206319012793396342462704415130684⟩]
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
end MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P146



open Set
namespace MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P147
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1800 1000).hull (ratio 1890 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : NarrowCurvTimeW47 := (⟨7,by decide⟩,⟨3,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨293226363134428226907066305264140744407,293226363134428226907066305264140744408⟩,⟨527807453641970808432719349475453339931,554197826324069348854355316949226006932⟩,⟨648323488890220809691523600939015185883,648616715253355237918430667244279326631⟩,⟨481414197773745395847237780955606413817,481631933729319229133464482801357479595⟩⟩
def K : DyadicBox := ⟨4550014348036810228475936292847464231116,4559684410807804649819412389500040972165⟩
def mask : ℕ := 1267650600228229401494018848255
def R : DyadicBox := ⟨-186085937898233994577643078624645839,-169667816703836757541251874077383509⟩
def obs : Array DyadicBox := #[⟨-5725275582799163369794514987390523966,-4765751372206078694549287037012404672⟩,⟨-10259860074251571033960555122945714256,-9645673401357455174461131425294688289⟩,⟨-6323980492851430935797167637938958006,-5871452606248182795051885247072665309⟩,⟨-2798449500575717192622400199105640803,-2596174113064663976207874028483942168⟩,⟨-327786416442623221727779201243278781,-312172417056577328595235398530452086⟩]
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
end MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P147
