import MathProofs.SequentialMiddleCurvatureReplayW48
import MathProofs.SequentialMiddleObsCacheN5W40Certified



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P120
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1890 1000).hull (ratio 1974 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨6,by decide⟩,⟨0,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨199892279283121287893284940707842572382,199892279283121287893284940707842572383⟩,⟨377796407845099234118308537937822461801,394587359304881422301344472957281237885⟩,⟨441961829494981167532053003905039927536,442161721774264288819946288845747770112⟩,⟨152509856644693002138329178282327606300,152578834417938001234728241682726668995⟩⟩
def K : DyadicBox := ⟨1722180589764901948517635972064217475051,1724324323478045813513630675081500207961⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-64141306880615918087041697081395349,-61460405031311864349995521802639613⟩
def obs : Array DyadicBox := #[⟨-1287776720144613099930490889866863052,-1165537218375129400611084756135931696⟩,⟨-4148008069027327675084888234076502781,-3984837884255189116065668881498852389⟩,⟨-2987550445653735293924542526519442468,-2922062313180750244393029139239859881⟩,⟨-753048114339918049842914095204736516,-720056895409827400437302554964682972⟩,⟨-61439640421719771696038466314420437,-59217170186147874504799340136527908⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P120



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P121
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1890 1000).hull (ratio 1974 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨6,by decide⟩,⟨0,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨202259608896169623472521413529701677519,202259608896169623472521413529701677520⟩,⟨382270660813760588363065471571136170510,399260467961038836734757270307631111425⟩,⟨447195995269431037497744845314170408994,447398254878327207121217366727700110675⟩,⟨157992816769765871085081909173344464382,158064274398336547643691172813857057997⟩⟩
def K : DyadicBox := ⟨1757140258613196024088210988376926204860,1759359498883783118048194440170763941669⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-66435074188344104893974469454002313,-63705757188917902578393712872242880⟩
def obs : Array DyadicBox := #[⟨-1339994690365582158520569415001766991,-1212204397288103186120240879233152841⟩,⟨-4284306699474814865420257078417408433,-4114877432759199956329144596543662857⟩,⟨-3097672029671979709331648862918123761,-3026976549405850201602138408371113619⟩,⟨-781793578113851060727221198685700688,-758995347103250084175714676495463381⟩,⟨-64411224783741223001614043346117069,-62040092847888484123614188347914637⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P121



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P122
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1890 1000).hull (ratio 1974 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨6,by decide⟩,⟨1,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨197552693699755476589695469088572138659,197552693699755476589695469088572138660⟩,⟨373374591092537850754524436577401342065,389969017363317310788058855980841401716⟩,⟨436789005770159358739816682154832998574,436986558463859114216406377623921570717⟩,⟨147217256487461178721848837209122112736,147283840502154738730316430532147495879⟩⟩
def K : DyadicBox := ⟨1688706563177064973768509161965451999084,1690778601951473011121248194500029324599⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-60368148392683601347494351981855270,-57956937020827542591319094534087295⟩
def obs : Array DyadicBox := #[⟨-1237777134614734341882855983978262394,-1120886226905673146757539213783011294⟩,⟨-4013929696830354170263331596645794117,-3857023441321200214309743784786095074⟩,⟨-2879638979156681542937225264398121384,-2818990181596422683621803046474934022⟩,⟨-713110256562047834649896275263338444,-694034362447920995309591256394622724⟩,⟨-58625489649756438913334675547187559,-56542409391611778282098548117129393⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P122



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P123
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1890 1000).hull (ratio 1974 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨6,by decide⟩,⟨1,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨204599194479535434776110885148972111243,204599194479535434776110885148972111244⟩,⟨386692477566321971726849572931557290248,403878809902602948248042887284070947597⟩,⟨452368818994252846289981167064377337958,452573418188732381724757277949526310072⟩,⟨163539102943953912936087513597386716800,163613069069211241707202885607154870002⟩⟩
def K : DyadicBox := ⟨1792804106033053763998980359810400034346,1795101023578813546625574319127546755825⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-67214629972847447350944862403431837,-64319672307653958822020031629330095⟩
def obs : Array DyadicBox := #[⟨-1393290740798272435639508375016949823,-1259875793192338947592243579088696320⟩,⟨-4419531437891406592988526447242258023,-4244028386845119899073629143890986454⟩,⟨-3207244630123089927189388014072495607,-3131088835733670922155406628244002214⟩,⟨-825256565778308002616247916719774245,-785908467418307984176671452597672945⟩,⟨-67475814920473099311211015899766802,-64949971747169569514340473659885552⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P123
