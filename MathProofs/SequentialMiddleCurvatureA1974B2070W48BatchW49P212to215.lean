import MathProofs.SequentialMiddleCurvatureReplayW48
import MathProofs.SequentialMiddleObsCacheN5W40Certified



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P212
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1974 1000).hull (ratio 2070 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨10,by decide⟩,⟨6,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨311836045274750576610929374800969777348,311836045274750576610929374800969777349⟩,⟨615564353372357638229974585857114340484,645500613718733693584623805838007439113⟩,⟨689469496102473524886764847684944177716,689781332147748275463375777059745147497⟩,⟨579013640155331421318149457228223032911,579275518780458210744344911528190569345⟩⟩
def K : DyadicBox := ⟨5770845731592622081704956528652503909637,5784354218885769500938636868661018835650⟩
def mask : ℕ := 1267650600228229049287909572607
def R : DyadicBox := ⟨-110952240809116435474173940456143182,-99827303742668372886779814121637639⟩
def obs : Array DyadicBox := #[⟨-7081669435043901325616159054197671320,-6184542435732927315119406143952070957⟩,⟨-13397603971619918334549573493311422626,-12168705881108905309497725588638004209⟩,⟨-5691748135148577686290060372330182460,-5180524800990228399303204751143322480⟩,⟨-2676247696951765056509484114608686305,-2410929344074998163856196059258960456⟩,⟨-464027668214911896972554140829670929,-427615195548620731021871492275914626⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P212



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P213
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1974 1000).hull (ratio 2070 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨10,by decide⟩,⟨6,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨337793927937950126364603966659678626340,337793927937950126364603966659678626341⟩,⟨666805213749513549443728230186205608395,699233430831556761574730210985534756526⟩,⟨746862374670807729392139370284549442837,747200168598745679518503974251209121467⟩,⟨735978908056502361847420896580263228628,736311779566252023702620996488259729422⟩⟩
def K : DyadicBox := ⟨8238191765351870229158628966211505826088,8260135726704880237705243845562435015432⟩
def mask : ℕ := 1267650600228229395993776357375
def R : DyadicBox := ⟨-136938345586457693574342968378977299,-120606445130046080276453914587378938⟩
def obs : Array DyadicBox := #[⟨-9267210659014711783910063563882996427,-7948050097704763113359181033940522513⟩,⟨-18001246820912259092487365563497472390,-16021616028505782021321508583560105167⟩,⟨-5666718397891926694536779757678800464,-5081751385697360426200181688118591499⟩,⟨-2612693807814553395436643108748742425,-2257321978609415037794106436689321364⟩,⟨-628420907186826216537825274987512008,-552999365067790079922684739121258552⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P213



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P214
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1974 1000).hull (ratio 2070 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨10,by decide⟩,⟨7,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨310705109768526251735133115669712156065,310705109768526251735133115669712156066⟩,⟨613331886683070820925152770332011796072,643159577220849341091725549436304163057⟩,⟨686968997698211542586379318745733577059,687279702807980068838114451861403289219⟩,⟨572736734990311098335091665514079918107,572995774671446471966179450075596914916⟩⟩
def K : DyadicBox := ⟨5685714141438359527979245737430242947075,5698946719121694699860157598875588152167⟩
def mask : ℕ := 1267650600228229049287909572607
def R : DyadicBox := ⟨-82761877809137982034869801629765220,-74481468836804336244284583305748712⟩
def obs : Array DyadicBox := #[⟨-6988017522523773156741240910136208789,-6107998170115110200309640590587109096⟩,⟨-13229075979480072607062793686836646236,-12030243734127254392599300275665397690⟩,⟨-5695035455388819669787341040718073046,-5185258337525800791835083618264229204⟩,⟨-2670581184695166846246546055401471907,-2410163506471065972550369403425837267⟩,⟨-469496706082024561245360605247532044,-411840634739371981547363928408246806⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P214



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P215
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1974 1000).hull (ratio 2070 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨10,by decide⟩,⟨7,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨338924863444174451240400225790936247623,338924863444174451240400225790936247624⟩,⟨669037680438800366748550045711308152807,701574467329441114067628467387238032582⟩,⟨749362873075069711692524899223760043494,749701797938513886143765299449550979745⟩,⟨743395866267038019087682038529084696206,743732092348569922307531736420775824530⟩⟩
def K : DyadicBox := ⟨8372362985990851046257914081608063289589,8394787041973890431061103921361614318100⟩
def mask : ℕ := 1267650600228229400391822868479
def R : DyadicBox := ⟨-103871818159676947427104578566196975,-91633801983175040280093874412055033⟩
def obs : Array DyadicBox := #[⟨-9364443245714020281695567828654488708,-8020018056509490924367817771934789104⟩,⟨-18240479306136399847740139316222361903,-16218074574720469814607062892912404527⟩,⟨-5620576296428787806758597311907050856,-5127133891942738805584844419928110999⟩,⟨-2601723947809059102454807507456573182,-2243863554714731252161882103535431570⟩,⟨-635284178798508364322874143159868394,-557460995770073242106859512811846577⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P215
