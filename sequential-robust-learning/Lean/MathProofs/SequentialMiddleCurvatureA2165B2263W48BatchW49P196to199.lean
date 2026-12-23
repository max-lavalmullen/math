import MathProofs.SequentialMiddleCurvatureReplayW48
import MathProofs.SequentialMiddleObsCacheN5W40Certified



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2165B2263W48.P196
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2165 1000).hull (ratio 2263 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨9,by decide⟩,⟨8,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨278970105565380160719926188937619039061,278970105565380160719926188937619039062⟩,⟨603970278549048047958640199049945219566,631309348894455303709192965565831885398⟩,⟨616802903405055535351756803741075695363,617081873510620915512476729930013314406⟩,⟨414555663722970428676026818842800554376,414743160631031473646029544676741214972⟩⟩
def K : DyadicBox := ⟨3830272212317021717329765651745928148282,3837814654078447469417827626524351452546⟩
def mask : ℕ := 1267650600227845468940939558911
def R : DyadicBox := ⟨-40095927441206544805642255708616906,-36754165896159957459977798208301513⟩
def obs : Array DyadicBox := #[⟨-4429127507960644494816028579665676249,-3898938549350928416151469213243982914⟩,⟨-9784500778958784648018442819443075399,-9114109464261149046977743465591613366⟩,⟨-5163838161544272911381948768017561548,-4720611230606439253153900548328939599⟩,⟨-2045438740887215393727418783612511969,-1908958671569883300220771188409390287⟩,⟨-303186922265734602180860620230819553,-272731215778710273252897137623139892⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2165B2263W48.P196



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2165B2263W48.P197
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2165 1000).hull (ratio 2263 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨9,by decide⟩,⟨8,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨308790346388968094353175405717253326180,308790346388968094353175405717253326181⟩,⟨668531099932115924274624753377853451179,698792553878234797521235943138144277148⟩,⟨682735455866008456614870822040847104183,683044246212397424709223997446564357513⟩,⟨562213146375839296503944773205383219232,562467426405860028885900424391817132953⟩⟩
def K : DyadicBox := ⟨5545115542364304950879243611261904332204,5557894984874663040833439341752707034438⟩
def mask : ℕ := 1267650600228229395999061180415
def R : DyadicBox := ⟨-51653627781354846718203598544865402,-46306640141520948217969947461125921⟩
def obs : Array DyadicBox := #[⟨-6093453756950731344585894450507129505,-5214906382488410696982525640194882326⟩,⟨-13809458212275315826531693234837984472,-12509431945234889741152746656217978791⟩,⟨-5424527554414657813606009543303482216,-4983833806807933352624032334758998029⟩,⟨-2211869207169411097011857444109275679,-1981501293662833667622999571020010300⟩,⟨-449356121061101925682229672329223179,-401710991567227921178966517339531523⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2165B2263W48.P197



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2165B2263W48.P198
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2165 1000).hull (ratio 2263 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨9,by decide⟩,⟨9,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨278519128232284123032193128344128437230,278519128232284123032193128344128437231⟩,⟨602993912622895126364698122865038066602,630288787189658970421853049442762653454⟩,⟨615805792521580196024179006768867974715,616084311649812480147211199897212103156⟩,⟨412548425612095359712805038544770684979,412735014678405669690060943130272616549⟩⟩
def K : DyadicBox := ⟨3809998302098935893518249274123948765459,3817482490537744276223880943706905065303⟩
def mask : ℕ := 1267650600227846594840846401535
def R : DyadicBox := ⟨-17297980146959141572985317613816875,-15912148114322608869649546768777660⟩
def obs : Array DyadicBox := #[⟨-4404524739750909385811483009216672430,-3878394155897556900095269533745527385⟩,⟨-9735191203553127546145362650186316968,-9071896426040697496024825225168720624⟩,⟨-5124388275588574107859673906853683311,-4748062764894774818736000634324824736⟩,⟨-2040121261751432427956357054065534439,-1905121123479815915998715726522110353⟩,⟨-301054920725195231484605184840618311,-270893454574263082223827296079175292⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2165B2263W48.P198



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2165B2263W48.P199
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2165 1000).hull (ratio 2263 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨9,by decide⟩,⟨9,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨309241323722064132040908466310743928012,309241323722064132040908466310743928013⟩,⟨669507465858268845868566829562760604145,699813115583031130808575859261213509094⟩,⟨683732566749483795942448619013054824834,684041808073205860074489527479365568766⟩,⟨564680022649501638992576774976241004032,564935418408275723858697343395497558092⟩⟩
def K : DyadicBox := ⟨5577836262326277153509340146815608194167,5590720874501606354111510534326937143241⟩
def mask : ℕ := 1267650600228229395999061180415
def R : DyadicBox := ⟨-22493896649848615822846569839888838,-20155425861760987898910640609803317⟩
def obs : Array DyadicBox := #[⟨-6118090583647394174784888144290831644,-5232968836087130370630694726091984951⟩,⟨-13883583299288667554314610795615822459,-12570485491346734132681367793634328855⟩,⟨-5430305484432232704804464918799467462,-4987551456830328595701893687080549991⟩,⟨-2211308569571967393345966826251778516,-1979780545437140932534476465643310543⟩,⟨-451723174795372086674999836254605601,-403460816657351783319067878824074973⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2165B2263W48.P199
