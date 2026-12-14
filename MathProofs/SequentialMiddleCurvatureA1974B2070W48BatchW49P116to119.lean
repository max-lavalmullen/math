import MathProofs.SequentialMiddleCurvatureReplayW48
import MathProofs.SequentialMiddleObsCacheN5W40Certified



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P116
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1974 1000).hull (ratio 2070 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨5,by decide⟩,⟨8,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨155231063048675264915062695326066962168,155231063048675264915062695326066962169⟩,⟨306426118458084972942333760573656183319,321328300510757798374179779324958611690⟩,⟨343215880400621010727203619365934053353,343371111463669685992118682061260120318⟩,⟨71424259660749667920842653655003094092,71456563713061178399323360418302507528⟩⟩
def K : DyadicBox := ⟨1232194509881714079547599210175693708154,1233354663689218028630390616713460429095⟩
def mask : ℕ := 1267650600228229260759214850047
def R : DyadicBox := ⟨-7233292279791771343178965150274067,-6974457637451637279428692025183159⟩
def obs : Array DyadicBox := #[⟨-544223301869911618882067419040481495,-496194288887399984731060006502414925⟩,⟨-1832171189496465297462422608719382998,-1768930437587003095369647093189234751⟩,⟨-1237016867731227970060966405340796902,-1212413313220936995230923520976325253⟩,⟨-281580865290310962376049953105588250,-277830986430701048446946598064210176⟩,⟨-24387731879102103694836292796032614,-23760644388018424994996712650811915⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P116



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P117
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1974 1000).hull (ratio 2070 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨5,by decide⟩,⟨8,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨185051303872263198548311912105701249287,185051303872263198548311912105701249288⟩,⟨365291273843847553934367714496654266092,383056199015584820995005658058801586027⟩,⟨409148432861573931990317637665705462173,409333484165446195188865949577811163426⟩,⟨121000259313853859489582729555115894586,121054985799296579462214833910409931633⟩⟩
def K : DyadicBox := ⟨1526529102909589639409304152164986542089,1528262534834329518520704670193643459115⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-13317562240104032699903867539489905,-12754168320068352829252750542756649⟩
def obs : Array DyadicBox := #[⟨-1004318037548585747921227271616522423,-903173835509249124620467993857471319⟩,⟨-3293182427677978631762527729934429912,-3158588677983248749578483217117456331⟩,⟨-2309728655060968364818382384624595652,-2262427779883153346352759367903201859⟩,⟨-561983060320505372853598092860375595,-541377027895419350932148207440655089⟩,⟨-46946726177468467574869478482296175,-45314990534353981401469859928024885⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P117



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P118
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1974 1000).hull (ratio 2070 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨5,by decide⟩,⟨9,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨154780085715579227227329634732576360337,154780085715579227227329634732576360338⟩,⟨305535889202553394546748698962105735305,320394777431249000360572343896433065900⟩,⟨342218769517145671399625822393726332705,342373549602861250626853152028458909068⟩,⟨70803561067358992221656331578853039207,70835584387606553954909002918327870980⟩⟩
def K : DyadicBox := ⟨1228563401557164120361887449513093592963,1229716852984154572028183158395698717935⟩
def mask : ℕ := 1267650600228229260759214850047
def R : DyadicBox := ⟨-3104443263014445110153242414645608,-2993678816488168875345012059428740⟩
def obs : Array DyadicBox := #[⟨-538488681845030070639434504192699631,-491083509874632710659861049638379202⟩,⟨-1812952512411647131072691916225381417,-1750565230122781996553585034779697434⟩,⟨-1223466177592334091063338299123981690,-1199236135713440359611759871467583144⟩,⟨-278427830565260103683544090245064943,-274722195776425244939810506449949962⟩,⟨-24132953852493161546517343214626478,-23515630259850291822491942415218946⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P118



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P119
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1974 1000).hull (ratio 2070 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨5,by decide⟩,⟨9,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨185502281205359236236044972699191851118,185502281205359236236044972699191851119⟩,⟨366181503099379132329952776108204714106,383989722095093619008613093487327131817⟩,⟨410145543745049271317895434637913182821,410331046026254630554131479610612374676⟩,⟨121887064212016114598217074589218953124,121942191785155877653214006780349309960⟩⟩
def K : DyadicBox := ⟨1531923533958132596650013201932473650407,1533667986371766823596237588611634261888⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-5822403745805238215202828690677618,-5577137100662694580158019752091560⟩
def obs : Array DyadicBox := #[⟨-1012652174492347377614877191967625913,-910522286633711157613857955575391561⟩,⟨-3317545874063294532483285752394848816,-3181710855108941623698258446258650547⟩,⟨-2327324296631791134655823435932597186,-2281453319950583448521607857792361736⟩,⟨-567302626172652486202538067975953218,-546452613315119627426476649253138843⟩,⟨-47392042961007810729889772398167302,-45738436296293287279899061401911646⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P119
