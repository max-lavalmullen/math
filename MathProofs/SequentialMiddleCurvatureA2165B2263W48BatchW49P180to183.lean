import MathProofs.SequentialMiddleCurvatureReplayW48
import MathProofs.SequentialMiddleObsCacheN5W40Certified



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2165B2263W48.P180
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2165 1000).hull (ratio 2263 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨9,by decide⟩,⟨0,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨292696561170649959746932560916506630052,292696561170649959746932560916506630053⟩,⟨633688054934457162852108994384236854062,662372317929180858907308385354054503811⟩,⟨647152096748307061000467892186396159044,647444793309477710960214824747312665678⟩,⟨478809449382859218403935332402748931457,479026007252322293581865651413333621170⟩⟩
def K : DyadicBox := ⟨4520296778466372528228080107742372734638,4529876826503921123496674296589729250781⟩
def mask : ℕ := 1267650600228229049652646772735
def R : DyadicBox := ⟨-169505731850522636304707505214306409,-154476349294359532110699160854800953⟩
def obs : Array DyadicBox := #[⟨-5193828714585667498569048216262397831,-4523756564879172615095094286113512330⟩,⟨-11416708805030944719962008840926472866,-10542380099565521532313865528437484824⟩,⟨-5262024585972132945601892941560938626,-4862710317009371334885223542465946947⟩,⟨-2170155687979590370732444825388688276,-1988033947775200662361590116855446688⟩,⟨-370005032146318107842218950737638353,-331265238341485476219057559365590199⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2165B2263W48.P180



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2165B2263W48.P181
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2165 1000).hull (ratio 2263 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨9,by decide⟩,⟨0,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨295063890783698295326169033738365735189,295063890783698295326169033738365735190⟩,⟨638813323546706809381155958043561816683,667729584843509242323120523349921658736⟩,⟨652386262522756930966159733595526640502,652681326413540629261485902629265006241⟩,⟨490521499355211271442089924144301238549,490743354397886627060109865313068448524⟩⟩
def K : DyadicBox := ⟨4655034194477258784334784824527059170519,4665023766587570862393298764799507334210⟩
def mask : ℕ := 1267650600228229313535437438975
def R : DyadicBox := ⟨-172984779325755401353391143278271545,-157287964553665303883028469745045920⟩
def obs : Array DyadicBox := #[⟨-5327332724640934123490746845899233637,-4629729353653161906831386113104463350⟩,⟨-11734722385930038505183423557067848212,-10810645050709217422819248341251502308⟩,⟨-5285548424322939943847604734086593379,-4877611030870242407435290952007797392⟩,⟨-2183720613993568603635150552495032631,-1993892098717460258703390583397623028⟩,⟨-382461506875051970262388681563543333,-341205878329955273837022467024342932⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2165B2263W48.P181



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2165B2263W48.P182
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2165 1000).hull (ratio 2263 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨9,by decide⟩,⟨1,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨290356975587284148443343089297236196329,290356975587284148443343089297236196330⟩,⟨628622852146470181379837788328516365052,657077835754024027927285411079645512295⟩,⟨641979273023485252208231570436189230083,642269629999072536356674913525486466283⟩,⟨467419304413986378606441816682351049115,467630710702730831966281907960814346748⟩⟩
def K : DyadicBox := ⟨4391991304769051762676057001475845388296,4401184764870606668430373617306383898007⟩
def mask : ℕ := 1267650600228227923752739930111
def R : DyadicBox := ⟨-162454080439321761579573675833560983,-147957609776145922450933465456960807⟩
def obs : Array DyadicBox := #[⟨-5062046922517075257154136970681922015,-4418161635919586398772421749073764875⟩,⟨-11112252916735510868214655392809266248,-10284967960096507117512880584797960027⟩,⟨-5279055756830651629396841627018814995,-4810703482743039837344140248730636960⟩,⟨-2154336785561096515641099658209245471,-1979937901229150634626301451944925476⟩,⟨-351000503554804460158150212588266817,-326985525902393908958914931158873651⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2165B2263W48.P182



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2165B2263W48.P183
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2165 1000).hull (ratio 2263 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨9,by decide⟩,⟨1,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨297403476367064106629758505357636168913,297403476367064106629758505357636168914⟩,⟨643878526334693790853427164099282305696,673024067018666073303143497624330650253⟩,⟨657559086247578739758396055345733569466,657856489723945803865025813851091205639⟩,⟨502282416195020122797735747838998999218,502509590512611719415916541935714964402⟩⟩
def K : DyadicBox := ⟨4793252012370615082909775480439709392247,4803665364190543119927063127998826739593⟩
def mask : ℕ := 1267650600228229313535437438975
def R : DyadicBox := ⟨-172267128777400711288498788190979057,-156405740154964117166982731991393579⟩
def obs : Array DyadicBox := #[⟨-5459224272640222093186664718575360275,-4733371741639302304506664183781383317⟩,⟨-12059068908923022142607935662201658194,-11083662825414422950771428133283842385⟩,⟨-5307557131052962959274078034010896603,-4893814099811187258526570885460520070⟩,⟨-2194660349377605900266522010745383359,-1997359945211081927175031416218381365⟩,⟨-385408484089936071683277443577242144,-358476347275887406511551096399448107⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2165B2263W48.P183
