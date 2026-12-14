import MathProofs.SequentialMiddleCurvatureReplayW48
import MathProofs.SequentialMiddleObsCacheN5W40Certified



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P160
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1890 1000).hull (ratio 1974 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨8,by decide⟩,⟨0,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨261761800541473735795716687513618610829,261761800541473735795716687513618610830⟩,⟨494729803023385360653904539400739174466,516717794268869154460744741151883137780⟩,⟨578755340997198429844329596092610748542,579017102797739903580125312780124367157⟩,⟨342474831408310920557104898238354272079,342629727306731685333476270874373428250⟩⟩
def K : DyadicBox := ⟨3147204267539776128068166681363312450450,3152841272922114556663035426085592033097⟩
def mask : ℕ := 1267650600228229401130549215231
def R : DyadicBox := ⟨-134921620207353242925105476242857179,-123415789405459728738077218193607114⟩
def obs : Array DyadicBox := #[⟨-3546911655581470584133038958064511391,-3104037925708207824491107236100427857⟩,⟨-8173290327918886343898305823606851661,-7340392174836244605662947392884921579⟩,⟨-5533273715438465253957947129354938719,-5246517024125684856058375719025195622⟩,⟨-1979381330074400439348432268036301854,-1893787580055238317490207225049959430⟩,⟨-198958528841024662511725539879194063,-189976664499450603148488034847858578⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P160



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P161
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1890 1000).hull (ratio 1974 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨8,by decide⟩,⟨0,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨264129130154522071374953160335477715966,264129130154522071374953160335477715967⟩,⟨499204055992046714898661473034052883175,521390902925026568894157538502233011320⟩,⟨583989506771648299810021437501741230000,584253635901802821881396390662076707720⟩,⟨351850972687933279560983792160955785791,352010109265358848660740003735881591222⟩⟩
def K : DyadicBox := ⟨3231008709566064344774354151473090902833,3236872781525367491628883817740674650249⟩
def mask : ℕ := 1267650600228229401131618762751
def R : DyadicBox := ⟨-137509247893264700316282162204649411,-126371627269489914860997801669699446⟩
def obs : Array DyadicBox := #[⟨-3680450231205503251612225129467866981,-3220678244848691173143561976183825911⟩,⟨-8289749444692391326206941842024714699,-7542941199133848372159746893162663916⟩,⟨-5591371069635756151694971539925557729,-5295525260025129571632909043118776073⟩,⟨-2035398688173334124263569690218889136,-1943077976398077095024748693220184877⟩,⟨-207524008149490342591506815295092628,-198197304713881553312564899076130257⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P161



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P162
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1890 1000).hull (ratio 1974 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨8,by decide⟩,⟨1,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨259422214958107924492127215894348177105,259422214958107924492127215894348177106⟩,⟨490307986270823977290120438040318054727,512099452327305042947459124175443301608⟩,⟨573582517272376621052093274342403819578,573841939487334728976585401558298167759⟩,⟨333373705032428040925900219773642350512,333524484636694177534188731858569371034⟩⟩
def K : DyadicBox := ⟨3067230731024393062533618100619607955956,3072652936845826354571404857549609491597⟩
def mask : ℕ := 1267650600228229401130199023615
def R : DyadicBox := ⟨-129457711125627920261488479441691879,-117519241911622557938984587891124495⟩
def obs : Array DyadicBox := #[⟨-3390044249965249486713659548211745837,-3020059017626937545213154981328922879⟩,⟨-8116073490031417030461802548908958757,-7090775444960212915753697340358613148⟩,⟨-5471536349650815386591148255500010265,-5194053790659937253727402314847647179⟩,⟨-1923952346693165546805310699349863456,-1844675292403551935472186543231116222⟩,⟨-190788990675049827153153365014086350,-182149006276583851059272554218325448⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P162



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P163
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1890 1000).hull (ratio 1974 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨8,by decide⟩,⟨1,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨266468715737887882678542631954748149689,266468715737887882678542631954748149690⟩,⟨503625872744608098262445574394474002911,526009244866590680407443155478672847489⟩,⟨589162330496470108602257759251948158962,589428799212207996484936301883902907115⟩,⟨361283842316758906375798430392146545851,361447245230515920806542798746010022363⟩⟩
def K : DyadicBox := ⟨3316794186534263593329965861518758641919,3322892734980542804250079959701399737734⟩
def mask : ℕ := 1267650600228229401135914778623
def R : DyadicBox := ⟨-136547906350796089313010873829489128,-126526137914598551279410975902636789⟩
def obs : Array DyadicBox := #[⟨-3816699145396032959226483549159851949,-3339574766979889936568141047313754967⟩,⟨-8357719408034890870756310402245655540,-7793309051295635563147901718990586790⟩,⟨-5644380881972441402412670389447823228,-5339898071679099245407276494425161893⟩,⟨-2102966920994440539127301883446154769,-1980640619701533679548010335881266615⟩,⟨-216289539327129945349657827338133970,-206625129950383328334875608489146138⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P163
