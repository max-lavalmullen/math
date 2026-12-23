import MathProofs.SequentialMiddleCurvatureReplayW48
import MathProofs.SequentialMiddleObsCacheN5W40Certified



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2070B2165W48.P160
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2070 1000).hull (ratio 2165 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨8,by decide⟩,⟨0,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨261761800541473735795716687513618610829,261761800541473735795716687513618610830⟩,⟨541846927120850633097133543153190524415,566714298172290637997726628466984292448⟩,⟨578755340997198429844329596092610748542,579017102797739903580125312780124367157⟩,⟨342474831408310920557104898238354272079,342629727306731685333476270874373428250⟩⟩
def K : DyadicBox := ⟨3147204267539776128068166681363312450450,3152841272922114556663035426085592033097⟩
def mask : ℕ := 1267650600228229401495098884095
def R : DyadicBox := ⟨-132779233130994286561110614886012735,-119772559126256343432042905502386494⟩
def obs : Array DyadicBox := #[⟨-3568216486578600346859415655158238441,-3188558492935397230767722130060925562⟩,⟨-8411436939899495847392804273662088258,-7296763795552062558820644854806207529⟩,⟨-5046169178647941483492264566439158521,-4785854655993034050721014875502989775⟩,⟨-1882840039846958574293418313521035145,-1772388468723328574906386995688678156⟩,⟨-214599914056019177862452477066487056,-206437027152006237836601682295993472⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2070B2165W48.P160



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2070B2165W48.P161
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2070 1000).hull (ratio 2165 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨8,by decide⟩,⟨0,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨264129130154522071374953160335477715966,264129130154522071374953160335477715967⟩,⟨546747299419860687746153041894438872048,571839566784540284526773592126309255070⟩,⟨583989506771648299810021437501741230000,584253635901802821881396390662076707720⟩,⟨351850972687933279560983792160955785791,352010109265358848660740003735881591222⟩⟩
def K : DyadicBox := ⟨3231008709566064344774354151473090902833,3236872781525367491628883817740674650249⟩
def mask : ℕ := 1267650600228229401495117758463
def R : DyadicBox := ⟨-134734183637633600367599433921540263,-123225705948531890959565911287006836⟩
def obs : Array DyadicBox := #[⟨-3693963186551896583275660805462665936,-3299413374718098803491955729144967103⟩,⟨-8475070171968208954130009783926447879,-7594639334441873375242731479080839939⟩,⟨-5089330092162679103690745881239964987,-4824482134986232862569856950540329749⟩,⟨-1922943144355233365573098462837136897,-1813615350144694754172448580060844605⟩,⟨-223513787054246539940180940802140078,-215184786554180504546775137905600563⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2070B2165W48.P161



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2070B2165W48.P162
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2070 1000).hull (ratio 2165 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨8,by decide⟩,⟨1,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨259422214958107924492127215894348177105,259422214958107924492127215894348177106⟩,⟨537003984963283403698703336901300726606,561649095384303656525455422411263803436⟩,⟨573582517272376621052093274342403819578,573841939487334728976585401558298167759⟩,⟨333373705032428040925900219773642350512,333524484636694177534188731858569371034⟩⟩
def K : DyadicBox := ⟨3067230731024393062533618100619607955956,3072652936845826354571404857549609491597⟩
def mask : ℕ := 1267650600228229401496301600767
def R : DyadicBox := ⟨-127070046728311686491470578670632494,-114325305277649663497277561711076342⟩
def obs : Array DyadicBox := #[⟨-3446899228333396827362757689929083475,-3081363513338120886537325747243273370⟩,⟨-8249950446574906498751208515357782810,-7101774000903134647909062412208185702⟩,⟨-4999950866767580123638500069088407516,-4744707000862185468320243728754568937⟩,⟨-1837413551647513966528126596540815433,-1734755777613623980452444762121945122⟩,⟨-206049101288383709082011799874552597,-198071170545566831656330323203556292⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2070B2165W48.P162



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2070B2165W48.P163
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2070 1000).hull (ratio 2165 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨8,by decide⟩,⟨1,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨266468715737887882678542631954748149689,266468715737887882678542631954748149690⟩,⟨551590241577427917144583248146328669855,576904769572527265999044798182029744080⟩,⟨589162330496470108602257759251948158962,589428799212207996484936301883902907115⟩,⟨361283842316758906375798430392146545851,361447245230515920806542798746010022363⟩⟩
def K : DyadicBox := ⟨3316794186534263593329965861518758641919,3322892734980542804250079959701399737734⟩
def mask : ℕ := 1267650600228229401494589276159
def R : DyadicBox := ⟨-134311096628352912400462526759639481,-122937413939980154079509456497726635⟩
def obs : Array DyadicBox := #[⟨-3821146915469145541834843125734956803,-3411253256428315330373094291751850002⟩,⟨-8659404201670434660652067250821976485,-7786516443333719274843645492735132651⟩,⟨-5128447262170983264290010618395902527,-4859763356363206407419828961741063901⟩,⟨-1966593558223561728707489593652105892,-1849139338627729928305299206002491901⟩,⟨-232579740830936965289747142086417299,-224111003997840571948345397279426303⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2070B2165W48.P163
