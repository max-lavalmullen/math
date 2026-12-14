import MathProofs.SequentialMiddleCurvatureReplayW48
import MathProofs.SequentialMiddleObsCacheN5W40Certified



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2165B2263W48.P212
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2165 1000).hull (ratio 2263 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨10,by decide⟩,⟨6,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨311836045274750576610929374800969777348,311836045274750576610929374800969777349⟩,⟨675125038019834998362662096444099567958,705684970456760554870533175174594606141⟩,⟨689469496102473524886764847684944177716,689781332147748275463375777059745147497⟩,⟨579013640155331421318149457228223032911,579275518780458210744344911528190569345⟩⟩
def K : DyadicBox := ⟨5770845731592622081704956528652503909637,5784354218885769500938636868661018835650⟩
def mask : ℕ := 1267650600228229395999061180415
def R : DyadicBox := ⟨-108651932616854474184260512317420079,-97140630032806308945265114125440028⟩
def obs : Array DyadicBox := #[⟨-6258786463150596199536287300312215890,-5335057022561145658445540282243661420⟩,⟨-14318285952784530380972281085458619252,-12927918493577481762630822474777110949⟩,⟨-5464989238031931126385282247887207207,-5010204488959457815125274457984637994⟩,⟨-2206257683538984923049221140938254129,-1968329419610253159389601305259959526⟩,⟨-455283521031545410702779147203929447,-421044371939661528713671895430498824⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2165B2263W48.P212



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2165B2263W48.P213
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2165 1000).hull (ratio 2263 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨10,by decide⟩,⟨6,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨337793927937950126364603966659678626340,337793927937950126364603966659678626341⟩,⟨731323853985662023579367587818204226025,764427658923581135963098776550852731410⟩,⟨746862374670807729392139370284549442837,747200168598745679518503974251209121467⟩,⟨735978908056502361847420896580263228628,736311779566252023702620996488259729422⟩⟩
def K : DyadicBox := ⟨8238191765351870229158628966211505826088,8260135726704880237705243845562435015432⟩
def mask : ℕ := 1267650600228229225574821789695
def R : DyadicBox := ⟨-134643437486596193435553180509090626,-116769593168777174087207033880919551⟩
def obs : Array DyadicBox := #[⟨-7501637928181668822382394228699963229,-6123483700080675421260586842704843444⟩,⟨-19485249965729500649741919787385602042,-17069892106119108055844507196184377056⟩,⟨-6019283029690792896952118467749359412,-5425772619169848097139212327790519787⟩,⟨-2000423502505338747474447524207404044,-1731883252107681184799108763165268398⟩,⟨-563428711466190140678031491607363362,-497089911752981689807686600861727549⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2165B2263W48.P213



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2165B2263W48.P214
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2165 1000).hull (ratio 2263 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨10,by decide⟩,⟨7,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨310705109768526251735133115669712156065,310705109768526251735133115669712156066⟩,⟨672676562648859335006563195424926817880,703125663406174907676606240760558609178⟩,⟨686968997698211542586379318745733577059,687279702807980068838114451861403289219⟩,⟨572736734990311098335091665514079918107,572995774671446471966179450075596914916⟩⟩
def K : DyadicBox := ⟨5685714141438359527979245737430242947075,5698946719121694699860157598875588152167⟩
def mask : ℕ := 1267650600228229395999061180415
def R : DyadicBox := ⟨-80997457276785143245147774855900228,-72506136285152502158925048863132622⟩
def obs : Array DyadicBox := #[⟨-6197693033623121202324232438426336231,-5290954707499769436623647653846847209⟩,⟨-14127088553689719855829644735621042115,-12770834097033950424634399733535622898⟩,⟨-5449559261803779209401950894559690539,-5000055152464639761816970713054069257⟩,⟨-2208840449039108064511220107302281117,-1973642888668586982893906129765416532⟩,⟨-449654510714040925612859525046594964,-416609274912662453055727405469856120⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2165B2263W48.P214



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2165B2263W48.P215
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2165 1000).hull (ratio 2263 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨10,by decide⟩,⟨7,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨338924863444174451240400225790936247623,338924863444174451240400225790936247624⟩,⟨733772329356637686935466488837376976103,766986965974166783157025710964888728374⟩,⟨749362873075069711692524899223760043494,749701797938513886143765299449550979745⟩,⟨743395866267038019087682038529084696206,743732092348569922307531736420775824530⟩⟩
def K : DyadicBox := ⟨8372362985990851046257914081608063289589,8394787041973890431061103921361614318100⟩
def mask : ℕ := 1267650600228229225574821789695
def R : DyadicBox := ⟨-102277426591592151598394178472705720,-88558825391966366175625143907325003⟩
def obs : Array DyadicBox := #[⟨-7546224963461595707839375209690518764,-6145869287126049282050741167875478523⟩,⟨-19744841762243751088974834174083917159,-17273516580361426322039210506241223780⟩,⟨-6058670422033011135128459892218078422,-5451220234274509213343487106791669518⟩,⟨-1986070338570322900787190972735483711,-1717798354939222759893973392433753764⟩,⟨-567014342963104801016111999490760936,-498726256448104604565711734517335532⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2165B2263W48.P215
