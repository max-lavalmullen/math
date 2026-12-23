import MathProofs.SequentialMiddleCurvatureReplayW48
import MathProofs.SequentialMiddleObsCacheN5W40Certified



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2165B2263W48.P216
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2165 1000).hull (ratio 2263 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨10,by decide⟩,⟨8,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨309904866194556384671142062340507058284,309904866194556384671142062340507058285⟩,⟨670944035311214572813022564967197781184,701314712198281098510794487076567472900⟩,⟨685199659156164166507895099834861105865,685509564022358722892566241897201612927⟩,⟨568322747918766970624610278443133012612,568579791224021953424530952472279612809⟩⟩
def K : DyadicBox := ⟨5626418867884379349313910256438883624094,5639459953465467245599023489014478571235⟩
def mask : ℕ := 1267650600228229395999061180415
def R : DyadicBox := ⟨-52122192365501848618372416119010342,-46698918866246604607397766634007800⟩
def obs : Array DyadicBox := #[⟨-6154245571461237401704310795420211877,-5259377437302275100776683153033497262⟩,⟨-13993413274408400914127785445668189563,-12660890851681813910407637700148275219⟩,⟨-5438936586004348083586095725462430021,-4993134603659344962168384921685363868⟩,⟨-2210312417382658691877830351355981873,-1977102527833048536324915032865002546⟩,⟨-445650052734098511965553812564778471,-413436339910344075858767227412943867⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2165B2263W48.P216



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2165B2263W48.P217
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2165 1000).hull (ratio 2263 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨10,by decide⟩,⟨8,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨339725107018144318304391279120141345403,339725107018144318304391279120141345404⟩,⟨735504856694282449129007119295106012797,768797917182060592322837464648879864650⟩,⟨751132211617117087771009118134632514685,751471936724135232089313509413752656034⟩,⟨748674058238224063872254192293205632251,749012671561714893390061634261678362084⟩⟩
def K : DyadicBox := ⟨8468896126480697243982643195372004223211,8491666809145400161375638783368905550213⟩
def mask : ℕ := 1267650600228229225574821789695
def R : DyadicBox := ⟨-66690556829746229427960428369822297,-57690096579879626591912481346288534⟩
def obs : Array DyadicBox := #[⟨-7577166569835384338500882176544587392,-6161009933097829895043361455107503294⟩,⟨-19930244248558372019123400411407185833,-17418730114901133519415022456660388619⟩,⟨-6087314978383482804817839106652249311,-5469851531985463073778431634632853224⟩,⟨-1975705678437837723977581935731557143,-1707709194785138144177632982959645899⟩,⟨-566036069591297261622245609025555052,-502241832403746687719278597309464634⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2165B2263W48.P217



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2165B2263W48.P218
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2165 1000).hull (ratio 2263 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨10,by decide⟩,⟨9,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨309453888861460346983409001747016456453,309453888861460346983409001747016456454⟩,⟨669967669385061651219080488782290628220,700294150493484765223454570953498240956⟩,⟨684202548272688827180317302862653385217,684512002161550287527300711864400401677⟩,⟨565845266141313116651878253799690083717,566101188921114705578450790323344398557⟩⟩
def K : DyadicBox := ⟨5593342488824260793366174233986966346856,5606277001418545038299960764104337040946⟩
def mask : ℕ := 1267650600228229395999061180415
def R : DyadicBox := ⟨-22534124050724522713016400749771784,-20186750904772207918479110552199886⟩
def obs : Array DyadicBox := #[⟨-6129685204925197012225596380262684974,-5241450702123710871603312470681355184⟩,⟨-13918667732108597789598041239120590548,-12599372190668933705235069045631735376⟩,⟨-5433053272455422638188409657864630545,-4989325210242048675891057621645503031⟩,⟨-2211011635154827688565703654723072024,-1978941550792497506480101710663789153⟩,⟨-452837530777776480105305907471571190,-404282658134216273923927447825534164⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2165B2263W48.P218



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2165B2263W48.P219
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2165 1000).hull (ratio 2263 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨10,by decide⟩,⟨9,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨340176084351240355992124339713631947235,340176084351240355992124339713631947236⟩,⟨736481222620435370722949195480013165763,769818478886856925610177380771949096596⟩,⟨752129322500592427098586915106840235336,752469498584943667454579039446553867287⟩,⟨751659561142969114899386988038195204484,751999524761758336570530989389637174286⟩⟩
def K : DyadicBox := ⟨8523888460912999635916050142993661897265,8546857054928519181494179861985041108904⟩
def mask : ℕ := 1267650600228229225574821789695
def R : DyadicBox := ⟨-29039598578765198593365224401634198,-25104471891684291187498888083289030⟩
def obs : Array DyadicBox := #[⟨-7594378070261934593788335557608149948,-6169284687517244058092406397710942412⟩,⟨-20035353009634373959152181861964041573,-17500975526711414505324399547923259217⟩,⟨-6103744436766655624518953832815418542,-5480582961693765389296187577071750449⟩,⟨-1969790839797195272720979999379059347,-1701980879261276341021626939233771824⟩,⟨-567365515418800946073650767603888471,-502811108004968369413222443409174183⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2165B2263W48.P219
