import MathProofs.SequentialMiddleCurvatureReplayW48
import MathProofs.SequentialMiddleObsCacheN5W40Certified



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P216
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2263 1000).hull (ratio 2353 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨10,by decide⟩,⟨8,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨309904866194556384671142062340507058284,309904866194556384671142062340507058285⟩,⟨701314712198281098510794487076567472895,729206150155791173131197272687213108145⟩,⟨685199659156164166507895099834861105865,685509564022358722892566241897201612927⟩,⟨568322747918766970624610278443133012612,568579791224021953424530952472279612809⟩⟩
def K : DyadicBox := ⟨5626418867884379349313910256438883624094,5639459953465467245599023489014478571235⟩
def mask : ℕ := 1267650600228229398198147350527
def R : DyadicBox := ⟨-50966795297672214211906993111924566,-45904522230293149465696015590363634⟩
def obs : Array DyadicBox := #[⟨-5583969394287875079775946769338974197,-4761780503596975839049903840744717759⟩,⟨-14166487378306385798473190741026773633,-12871331734838222299439365651329406184⟩,⟨-5435395601049823473686812697435887566,-5036241184608340831781673179406801161⟩,⟨-1997020523904112052937583914560231026,-1800879614754086896237201982830747135⟩,⟨-433629823203345855850441250259997375,-403262650199664926344233116489922324⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P216



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P217
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2263 1000).hull (ratio 2353 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨10,by decide⟩,⟨8,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨339725107018144318304391279120141345403,339725107018144318304391279120141345404⟩,⟨768797917182060592322837464648879864646,799373176813693580970232679769692585736⟩,⟨751132211617117087771009118134632514685,751471936724135232089313509413752656034⟩,⟨748674058238224063872254192293205632251,749012671561714893390061634261678362084⟩⟩
def K : DyadicBox := ⟨8468896126480697243982643195372004223211,8491666809145400161375638783368905550213⟩
def mask : ℕ := 1267650600228226586746935050239
def R : DyadicBox := ⟨-64183211587462595346080601818403834,-57017146625522251220266275024788553⟩
def obs : Array DyadicBox := #[⟨-6442716685755120875719624824666328271,-5205061859267598284346283188848364722⟩,⟨-19625295487522697429808603579404035173,-17841308083392405890282757185836727565⟩,⟨-6457266161100459412109608136633019504,-5860110685125331592459990527784110391⟩,⟨-1729183032775251547221837328110739883,-1526930042778650151926269190082844956⟩,⟨-523394040064669438866499556435611453,-461492093415400148024485939630498335⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P217



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P218
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2263 1000).hull (ratio 2353 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨10,by decide⟩,⟨9,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨309453888861460346983409001747016456453,309453888861460346983409001747016456454⟩,⟨700294150493484765223454570953498240952,728145000491016196451961381110729722037⟩,⟨684202548272688827180317302862653385217,684512002161550287527300711864400401677⟩,⟨565845266141313116651878253799690083717,566101188921114705578450790323344398557⟩⟩
def K : DyadicBox := ⟨5593342488824260793366174233986966346856,5606277001418545038299960764104337040946⟩
def mask : ℕ := 1267650600228229398198147350527
def R : DyadicBox := ⟨-22028349446668029798975729213946445,-19849826249044450074038582372749060⟩
def obs : Array DyadicBox := #[⟨-5566399298006665386221258476607333993,-4749902098163607220049296693231389084⟩,⟨-14091249651133767282085677496015540871,-12808856255725657202531139939574231389⟩,⟨-5425354238545377367484649668574137932,-5028662850941236029587292164183671764⟩,⟨-1998806087525379454351122901937055437,-1803340302447905109092101888192908103⟩,⟨-431730602349282658928149247349694477,-401789899624172313418063323241632153⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P218



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P219
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2263 1000).hull (ratio 2353 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨10,by decide⟩,⟨9,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨340176084351240355992124339713631947235,340176084351240355992124339713631947236⟩,⟨769818478886856925610177380771949096591,800434326478468557649468571346175971847⟩,⟨752129322500592427098586915106840235336,752469498584943667454579039446553867287⟩,⟨751659561142969114899386988038195204484,751999524761758336570530989389637174286⟩⟩
def K : DyadicBox := ⟨8523888460912999635916050142993661897265,8546857054928519181494179861985041108904⟩
def mask : ℕ := 1267650600228226586746935050239
def R : DyadicBox := ⟨-27940160017358518096530337947342577,-24812596755046883664373891981658271⟩
def obs : Array DyadicBox := #[⟨-6450120526415142252349255247482952447,-5205920256225312775223880903770318816⟩,⟨-19722495208858174926109771607704791865,-17921581029291841977699205955225117657⟩,⟨-6480992694513340546727933093258925964,-5877447244339661908021982356659760112⟩,⟨-1723448650091858548562469435813187437,-1521727708725957485052316399026349874⟩,⟨-520369469675856568305451877517169602,-464405137651311507423683635866808463⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P219
