import MathProofs.SequentialNarrowCurvatureReplayW47
import MathProofs.SequentialNarrowObsCacheN5W40Certified



open Set
namespace MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P084
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1800 1000).hull (ratio 1890 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : NarrowCurvTimeW47 := (⟨4,by decide⟩,⟨2,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨163076428327088721736308343066643289678,163076428327088721736308343066643289679⟩,⟨293537570988759699125355017519957921420,308214449538197684081622768395955817494⟩,⟨360561983031193163758977746520348313477,360725059459520252480714054863414956771⟩,⟨82810122237982986521717096243403167837,82847575934155751327923209810225150280⟩⟩
def K : DyadicBox := ⟨1298891302622835062736749745812886818005,1300176263517666802095378433604873699639⟩
def mask : ℕ := 1267650600228229366312331116543
def R : DyadicBox := ⟨-37061636395600042465270817858840862,-35710415888456792293619550941833162⟩
def obs : Array DyadicBox := #[⟨-646680434782898242959379819598273747,-589671806138150285612148151820502169⟩,⟨-2196301592530991170189114669918349191,-2119745011273219650692317628671045722⟩,⟨-1490252402656156267702243242814193816,-1458335155995189793446712804642485711⟩,⟨-333755624223213679012845770183060152,-328850934980279088184325198112768424⟩,⟨-27786307530116442052895762386651244,-27007829976065932608569740674473939⟩]
def chunk (j : Fin 5) : DyadicBox := obs[j.val]?.getD (integer 0)
theorem aff : fixedAffineDataW43 A B (narrowCurvTimeBoxW47 p) = T := by decide +kernel
theorem coeff : narrowCurvCoeffW47 B W p = some K := by decide +kernel

theorem chunk00 :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) 0 =
      some (chunk 0) := by decide +kernel

theorem chunk01 :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) 1 =
      some (chunk 1) := by decide +kernel

theorem chunk02 :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) 2 =
      some (chunk 2) := by decide +kernel

theorem chunk03 :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) 3 =
      some (chunk 3) := by decide +kernel

theorem chunk04 :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) 4 =
      some (chunk 4) := by decide +kernel

theorem chunks (j : Fin 5) :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) j =
      some (chunk j) := by
  fin_cases j
  · exact chunk00
  · exact chunk01
  · exact chunk02
  · exact chunk03
  · exact chunk04

theorem cert :
    narrowCurvHybridRowW47 B W K (fixedAffineDataW43 A B (narrowCurvTimeBoxW47 p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) p = some R := by
  rw [aff,narrowCurvHybridRow_from_chunks_w47 _ _ _ _ _ _ _ _ chunks]
  decide +kernel
#print axioms cert
end MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P084



open Set
namespace MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P085
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1800 1000).hull (ratio 1890 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : NarrowCurvTimeW47 := (⟨4,by decide⟩,⟨2,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨177205938593849741727066264365124921777,177205938593849741727066264365124921778⟩,⟨318970689468929535108719275857224859198,334919223942376011864155239650086102161⟩,⟨391802330231001778958543510511291202048,391979536169595628700270576775656326974⟩,⟨106253848407745098107985885605250755454,106301905326970672553082215720856929478⟩⟩
def K : DyadicBox := ⟨1437641376471937018436459767920624361493,1439195751609866735312792861334337670325⟩
def mask : ℕ := 1267650600228228838546749784063
def R : DyadicBox := ⟨-49634144664755249719696164539533769,-47692346837431706985451826689839803⟩
def obs : Array DyadicBox := #[⟨-859362340484474654629878810625794987,-778116420954713211723983631271866221⟩,⟨-2911451521154045547275783603586410822,-2799863957594195654742365468473885897⟩,⟨-2018628835191403897880981289423978382,-1973566641378491032349253987714800300⟩,⟨-460398832686794285537678451857832571,-453541348383737762622289547807088122⟩,⟨-37555136382136360548153761895896483,-36331394634595839752537833479354073⟩]
def chunk (j : Fin 5) : DyadicBox := obs[j.val]?.getD (integer 0)
theorem aff : fixedAffineDataW43 A B (narrowCurvTimeBoxW47 p) = T := by decide +kernel
theorem coeff : narrowCurvCoeffW47 B W p = some K := by decide +kernel

theorem chunk00 :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) 0 =
      some (chunk 0) := by decide +kernel

theorem chunk01 :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) 1 =
      some (chunk 1) := by decide +kernel

theorem chunk02 :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) 2 =
      some (chunk 2) := by decide +kernel

theorem chunk03 :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) 3 =
      some (chunk 3) := by decide +kernel

theorem chunk04 :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) 4 =
      some (chunk 4) := by decide +kernel

theorem chunks (j : Fin 5) :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) j =
      some (chunk j) := by
  fin_cases j
  · exact chunk00
  · exact chunk01
  · exact chunk02
  · exact chunk03
  · exact chunk04

theorem cert :
    narrowCurvHybridRowW47 B W K (fixedAffineDataW43 A B (narrowCurvTimeBoxW47 p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) p = some R := by
  rw [aff,narrowCurvHybridRow_from_chunks_w47 _ _ _ _ _ _ _ _ chunks]
  decide +kernel
#print axioms cert
end MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P085



open Set
namespace MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P086
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1800 1000).hull (ratio 1890 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : NarrowCurvTimeW47 := (⟨4,by decide⟩,⟨3,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨160483459426823057710766504644883537533,160483459426823057710766504644883537534⟩,⟨288870226968281503879379708360790367559,303313738316695579073348693778829885940⟩,⟨354828928792705780598504741769837501485,354989412252132603656215508274482385026⟩,⟨78922473007381915237421761300207421421,78958168381876434421156461327932526547⟩⟩
def K : DyadicBox := ⟨1276090330039697853202734808934545433819,1277332266876251243081842867578300580494⟩
def mask : ℕ := 1267650600228229366312331116543
def R : DyadicBox := ⟨-32400563352520581791949100145608726,-31239176079138199636027750919999210⟩
def obs : Array DyadicBox := #[⟨-611141142404422880469031250919849099,-558024591218580169964564875720349518⟩,⟨-2074745628777697858222525060756018892,-2003747294330606439156570697681530992⟩,⟨-1402875601177874000081031812260832028,-1373538815698921353624382047276536957⟩,⟨-313698455962930190695530398603696000,-309118593696798173601152370330298523⟩,⟨-26244238518905941337900390391058639,-25530331386118196218558676099100317⟩]
def chunk (j : Fin 5) : DyadicBox := obs[j.val]?.getD (integer 0)
theorem aff : fixedAffineDataW43 A B (narrowCurvTimeBoxW47 p) = T := by decide +kernel
theorem coeff : narrowCurvCoeffW47 B W p = some K := by decide +kernel

theorem chunk00 :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) 0 =
      some (chunk 0) := by decide +kernel

theorem chunk01 :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) 1 =
      some (chunk 1) := by decide +kernel

theorem chunk02 :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) 2 =
      some (chunk 2) := by decide +kernel

theorem chunk03 :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) 3 =
      some (chunk 3) := by decide +kernel

theorem chunk04 :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) 4 =
      some (chunk 4) := by decide +kernel

theorem chunks (j : Fin 5) :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) j =
      some (chunk j) := by
  fin_cases j
  · exact chunk00
  · exact chunk01
  · exact chunk02
  · exact chunk03
  · exact chunk04

theorem cert :
    narrowCurvHybridRowW47 B W K (fixedAffineDataW43 A B (narrowCurvTimeBoxW47 p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) p = some R := by
  rw [aff,narrowCurvHybridRow_from_chunks_w47 _ _ _ _ _ _ _ _ chunks]
  decide +kernel
#print axioms cert
end MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P086



open Set
namespace MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P087
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1800 1000).hull (ratio 1890 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : NarrowCurvTimeW47 := (⟨4,by decide⟩,⟨3,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨179798907494115405752608102786884673922,179798907494115405752608102786884673923⟩,⟨323638033489407730354694585016392413059,339819935163878116872429314267212033715⟩,⟨397535384469489162119016515261802014041,397715183376983277524769123364588898718⟩,⟨110986715222795504338727770581326388862,111036912742118342649147819324239697954⟩⟩
def K : DyadicBox := ⟨1466010159138138385571962551781475457006,1467621153696321553087748808890676173386⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-48313520117356848700576051746411183,-46414778405640483748188821998025909⟩
def obs : Array DyadicBox := #[⟨-902046116794529746125641223449777847,-815796946526980156718849100989892816⟩,⟨-3051079382210762668216670750785539956,-2932261376767510947801045536322318577⟩,⟨-2123959533961589742946509843142128422,-2078057429098376427717218187780977052⟩,⟨-487069876483990645316886777393468029,-479832835671881669145510599912293224⟩,⟨-39629383208891233135899511372666915,-38304197447685372354448108027230899⟩]
def chunk (j : Fin 5) : DyadicBox := obs[j.val]?.getD (integer 0)
theorem aff : fixedAffineDataW43 A B (narrowCurvTimeBoxW47 p) = T := by decide +kernel
theorem coeff : narrowCurvCoeffW47 B W p = some K := by decide +kernel

theorem chunk00 :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) 0 =
      some (chunk 0) := by decide +kernel

theorem chunk01 :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) 1 =
      some (chunk 1) := by decide +kernel

theorem chunk02 :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) 2 =
      some (chunk 2) := by decide +kernel

theorem chunk03 :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) 3 =
      some (chunk 3) := by decide +kernel

theorem chunk04 :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) 4 =
      some (chunk 4) := by decide +kernel

theorem chunks (j : Fin 5) :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) j =
      some (chunk j) := by
  fin_cases j
  · exact chunk00
  · exact chunk01
  · exact chunk02
  · exact chunk03
  · exact chunk04

theorem cert :
    narrowCurvHybridRowW47 B W K (fixedAffineDataW43 A B (narrowCurvTimeBoxW47 p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) p = some R := by
  rw [aff,narrowCurvHybridRow_from_chunks_w47 _ _ _ _ _ _ _ _ chunks]
  decide +kernel
#print axioms cert
end MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P087
