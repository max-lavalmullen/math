import MathProofs.SequentialMiddleCurvatureReplayW48
import MathProofs.SequentialMiddleObsCacheN5W40Certified



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P156
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1890 1000).hull (ratio 1974 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨7,by decide⟩,⟨8,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨217100584307027712817494442131843000615,217100584307027712817494442131843000616⟩,⟨410320104340282377225064495629183271161,428556553422072705101734028768258083217⟩,⟨480009391902838273039480211553504874359,480226492487145300752297705995636717363⟩,⟨195385724478355426178816864028719522646,195474094322081502807572547820681856223⟩⟩
def K : DyadicBox := ⟨2003837925018866387163466972038566441850,2006607243759762540946579773169178476090⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-21717420410041211972314637039418385,-20760239443644485171806178211824194⟩
def obs : Array DyadicBox := #[⟨-1710318007151265948350886418055928934,-1544401151688980470750822449229450488⟩,⟨-5147662844594252269476567104050793281,-4943101317279984116820846527011712325⟩,⟨-3797194148032535573980365124753685088,-3686414913384965399985273780452946454⟩,⟨-1026235433129616278981210133943727418,-992335763027467113532577197328195765⟩,⟨-86235469462824153093006416682767401,-82741533023400672953714068337000705⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P156



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P157
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1890 1000).hull (ratio 1974 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨7,by decide⟩,⟨8,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨246920825130615646450743658911477287733,246920825130615646450743658911477287734⟩,⟨466680359496863571791905515342692073814,487421708807835286093767982691256165988⟩,⟨545941944363791194302594229853276283177,546188865188921809949044973512187760468⟩,⟨287463700098024310793200687262569264360,287593715340040604013821764009408961005⟩⟩
def K : DyadicBox := ⟨2683588866467049916758179881886160714749,2688007887291233355077092781154749470716⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-30515289821998088254296668036490211,-29075849421730342808665961301034433⟩
def obs : Array DyadicBox := #[⟨-2760728455841665654815165905676759410,-2496794747065435509953946764913038000⟩,⟨-6910769040382250457057505259466498697,-6689426006343533888571863343768774069⟩,⟨-5073830999829010684910426087480897026,-4848694804588762994029036702527334215⟩,⟨-1637593481566800809793134251653062655,-1574900753115242021875463313019407562⟩,⟨-151874441731000417773996901019204634,-145015240951513381011442485050474127⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P157



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P158
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1890 1000).hull (ratio 1974 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨7,by decide⟩,⟨9,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨216649606973931675129761381538352398783,216649606973931675129761381538352398784⟩,⟨409467757180730865995249011107486033699,427666324166541126706148967156707635201⟩,⟨479012281019362933711902414581297153709,479228930626336865387032175962835506111⟩,⟨194170643155988703202413916673584045193,194258463437832207817159467970134739025⟩⟩
def K : DyadicBox := ⟨1995580792494560859616852724713478060499,1998331234114172958530690746385358592081⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-9366442864214990797989077665417895,-8954411105994232849166428269125014⟩
def obs : Array DyadicBox := #[⟨-1697838722151526065391060612211095658,-1533169441520004602108850299831385879⟩,⟨-5121293061175769797743645808448895819,-4917641239157593488675102020722622345⟩,⟨-3775991863299133709014962745713830037,-3666621732243832458579562917053582318⟩,⟨-1018136450054863333886030293862605499,-984652204871179193408090199256518045⟩,⟨-85482919875071878867561237018125680,-82028274610585184126705894840944538⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P158



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P159
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1890 1000).hull (ratio 1974 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨7,by decide⟩,⟨9,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨247371802463711684138476719504967889565,247371802463711684138476719504967889566⟩,⟨467532706656415083021720999864389311277,488311938063366864489353044302806614004⟩,⟨546939055247266533630172026825484003828,547186427049730245314310503544988971721⟩,⟨289041653654170460237032756833095201339,289172382579387181385941410273544362451⟩⟩
def K : DyadicBox := ⟨2696246298933532512771782193821335585060,2700697660530152406810888712975474426828⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-13298450513659066524106380386089315,-12670746406708900338688517314617041⟩
def obs : Array DyadicBox := #[⟨-2780590226743914374545549124369324686,-2514888157718999282991928866511152640⟩,⟨-6938122156834610066570002548193133737,-6717398769559731660455420372491586379⟩,⟨-5090014494681783961264781759871352691,-4862957140234922149759893955768483729⟩,⟨-1647971165915225528080946420930364850,-1584368663406413353936736689922738162⟩,⟨-153145984454889693009843379491949519,-146225123317015778042218012230977152⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P159
