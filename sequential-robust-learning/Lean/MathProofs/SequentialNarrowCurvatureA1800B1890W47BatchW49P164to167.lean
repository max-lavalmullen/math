import MathProofs.SequentialNarrowCurvatureReplayW47
import MathProofs.SequentialNarrowObsCacheN5W40Certified



open Set
namespace MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P164
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1800 1000).hull (ratio 1890 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : NarrowCurvTimeW47 := (⟨8,by decide⟩,⟨2,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨314313035847505816608919279702984716992,314313035847505816608919279702984716993⟩,⟨565763464525510469896054703465372490584,594051637751785993390857438638641115117⟩,⟨694946122258835360522320527423299209269,695260435294682866338929446703002193989⟩,⟨592921273427064490268044936305552179130,593189442252676007450436634603293270133⟩⟩
def K : DyadicBox := ⟨5962906574967578977593434536235042027877,5977041688916895096888023829672153055946⟩
def mask : ℕ := 1267650600227846594841181943295
def R : DyadicBox := ⟨-237063614275946623823419599518720014,-212638295335260404910146126293725986⟩
def obs : Array DyadicBox := #[⟨-7746029153427947014369621964737399510,-6393758397702434673315309263929452069⟩,⟨-12373824256135795613766489258316109077,-11583735029902015749202031455997627705⟩,⟨-6279301591727467458316257896684179405,-5658468499595494603668512337950974964⟩,⟨-3151816140014446687658897620868830850,-2884709902725291672539083949424053203⟩,⟨-479021076187284606945732486710743573,-415247347557477386116736430944154711⟩]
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
end MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P164



open Set
namespace MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P165
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1800 1000).hull (ratio 1890 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : NarrowCurvTimeW47 := (⟨8,by decide⟩,⟨2,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨328442546114266836599677201001466349091,328442546114266836599677201001466349092⟩,⟨591196583005680305879418961802639428363,620756412155964321173389909892771399785⟩,⟨726186469458643975721886291414242097839,726514912004758242558485968615243564192⟩,⟨676531594203865416312736678538845329921,676837578642673134728074867900463984538⟩⟩
def K : DyadicBox := ⟨7222972915980344637358617372046862488519,7241350949290879290819601626496701308314⟩
def mask : ℕ := 1267650600228227994121819641343
def R : DyadicBox := ⟨-265487963251051623926125454261830425,-233612702464509239972405510408268696⟩
def obs : Array DyadicBox := #[⟨-9488267086435934493904819982535061062,-7521429321777299672120367096071625838⟩,⟨-14224374969533281645527085885967578514,-13182962215503648083188153541044409662⟩,⟨-6059894794143871510805816855432364768,-5451126213061761634370083445484817425⟩,⟨-3277590605545680022419223570449072773,-2930921788709367866863550014267220892⟩,⟨-580514237785044647291870716848167107,-506409023320130201566068176046502287⟩]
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
end MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P165



open Set
namespace MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P166
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1800 1000).hull (ratio 1890 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : NarrowCurvTimeW47 := (⟨8,by decide⟩,⟨3,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨311720066947240152583377441281224964847,311720066947240152583377441281224964848⟩,⟨561096120505032274650079394306204936723,589150926530283888382583364021515183563⟩,⟨689213068020347977361847522672788397276,689524788087295217514430900114069622245⟩,⟨578367838663576311391629688524134077913,578629425202999005336175880151689091077⟩⟩
def K : DyadicBox := ⟨5762042766190746719248777197902528618669,5775522670134340225174501799515334331172⟩
def mask : ℕ := 1267650600227851098406449575423
def R : DyadicBox := ⟨-215301624253906271521885894727287270,-193556131143993014112240352506268441⟩
def obs : Array DyadicBox := #[⟨-7473800270431218908876446252555357394,-6176904426055497542689048985316497207⟩,⟨-12095786918430838235265038594936855565,-11300358998269755291110219579835065018⟩,⟨-6276863729377925800597608866527042672,-5719873536138985709878350298503714447⟩,⟨-3118980582836324585367718389312245104,-2861579162946515137748170337985865161⟩,⟨-463297371885501964244757260095448850,-397707161248529401282387992596469040⟩]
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
end MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P166



open Set
namespace MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P167
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1800 1000).hull (ratio 1890 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : NarrowCurvTimeW47 := (⟨8,by decide⟩,⟨3,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨331035515014532500625219039423226101235,331035515014532500625219039423226101236⟩,⟨595863927026158501125394270961806982222,625657123377466426181663984509897331337⟩,⟨731919523697131358882359296164752909830,732250559212145891382984515204176135935⟩,⟨692681551071313450087995409715703217677,692994839877768137311011237580793992550⟩⟩
def K : DyadicBox := ⟨7488460429698693307645894894169725072570,7507759159302071148578130007207646139981⟩
def mask : ℕ := 1267650600228227994121819641343
def R : DyadicBox := ⟨-251095961868112278867535729178433572,-220360937569705834634765847027649515⟩
def obs : Array DyadicBox := #[⟨-9808499611060516778636312319671158967,-7757101955095572547735348035125487191⟩,⟨-14610066742599396410801372333943592454,-13506966298062837808262752450945682718⟩,⟨-6014231451487710527490608571740263203,-5407109215544203435401184425834459313⟩,⟨-3287200075511167911077258339924855923,-2926506246365653975517834497588026902⟩,⟨-601317662218098581363384334904650755,-522582717677322219981913588605800877⟩]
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
end MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P167
