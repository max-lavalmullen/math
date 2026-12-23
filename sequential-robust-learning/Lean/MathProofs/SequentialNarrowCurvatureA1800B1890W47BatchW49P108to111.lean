import MathProofs.SequentialNarrowCurvatureReplayW47
import MathProofs.SequentialNarrowObsCacheN5W40Certified



open Set
namespace MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P108
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1800 1000).hull (ratio 1890 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : NarrowCurvTimeW47 := (⟨5,by decide⟩,⟨4,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨195926010231329425938498810769273463042,195926010231329425938498810769273463043⟩,⟨352666818416392966689297859384692233475,370300159337212615023762752353926845152⟩,⟨433192408621469360750020870610863626785,433388334631700690175959369421632900252⟩,⟨143610481015109094041684370793500483746,143675433742840938950794133059802383565⟩⟩
def K : DyadicBox := ⟨1666043611819088890931417731757005627540,1668067451735103340643703469915848215705⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-57378361871367889906951601834720947,-54901942548118644090844778985284311⟩
def obs : Array DyadicBox := #[⟨-1196984123869751788691141211909546649,-1075792776719478791972184841871908993⟩,⟨-3960527873758687802281246271831996269,-3792921068981586367231713926309847038⟩,⟨-2841646713236902964003980871491978275,-2773486869314151905055675886096354892⟩,⟨-684142310065942118718107649387055560,-666091536929265088990627949863692449⟩,⟨-54924822044960442659469216998339952,-52796450432067041887323158758390057⟩]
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
end MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P108



open Set
namespace MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P109
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1800 1000).hull (ratio 1890 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : NarrowCurvTimeW47 := (⟨5,by decide⟩,⟨4,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨219974660449817584961181264980665462070,219974660449817584961181264980665462071⟩,⟨395954388809671652930126276965197831725,415752108250155235576632590813457723315⟩,⟨486363974254546680349171776872251336636,486583948914996497934132958137232002102⟩,⟨203248720648526649415391671481255308795,203340646799882835145565977981246830878⟩⟩
def K : DyadicBox := ⟨2057684299887828940430941661804032449905,2060577471050026130568059270633269704519⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-80945278156700499956607233186039202,-77050041355731470659325734224165484⟩
def obs : Array DyadicBox := #[⟨-1764260612567258924631264607241013785,-1578646729014600361222576531818395318⟩,⟨-5376542865084574188986714903535956104,-5138511836059695406192037858764651718⟩,⟨-4023134768043193798281397074671126983,-3896114973581679562104118634308876967⟩,⟨-1075583927280610298741730385586594752,-1037082722117699405587140398322776953⟩,⟨-87740202368270962942981149974637857,-83695402925212377754201515315271461⟩]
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
end MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P109



open Set
namespace MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P110
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1800 1000).hull (ratio 1890 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : NarrowCurvTimeW47 := (⟨5,by decide⟩,⟨5,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨193841247138413696805580407283038266295,193841247138413696805580407283038266296⟩,⟨348914244849144654250044733109468879330,366359957091601886962546969764942323300⟩,⟨428582997423032683637138280502797606778,428776838670171097333943860910080645047⟩,⟨139074798225456553245574543923326287082,139137699536277655259706418434372567633⟩⟩
def K : DyadicBox := ⟨1637710276168249746709086367133003741989,1639674251260042538373294202560939031603⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-47867753403375396888659588667252105,-45773481524545313021014259591601325⟩
def obs : Array DyadicBox := #[⟨-1155700701901976948064497958642929375,-1039395210263081901731895362273959389⟩,⟨-3839875886040958854717168464632701696,-3678814189947567081576524816377816619⟩,⟨-2748531777194306823797648962225889341,-2675316328487718400304240113151023792⟩,⟨-656242578314008253392878582505817127,-639000411937961066771029916066119471⟩,⟨-52690834637810351149730810516147182,-50684876078846252631185378396607487⟩]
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
end MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P110



open Set
namespace MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P111
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1800 1000).hull (ratio 1890 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : NarrowCurvTimeW47 := (⟨5,by decide⟩,⟨5,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨222059423542733314094099668466900658817,222059423542733314094099668466900658818⟩,⟨399706962376919965369379403240421185870,419692310495765963637848373402442245167⟩,⟨490973385452983357462054366980317356644,491195444876526090776148466648784257306⟩,⟨209082400098688309984409694717957202048,209176964730121457116921865543248001331⟩⟩
def K : DyadicBox := ⟨2098103784397089218860314140760196662407,2101090766212114642638374364964900631923⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-71670486009544935196555162871972834,-68189721209309298316396751459565200⟩
def obs : Array DyadicBox := #[⟨-1823182775536338414083893809074498317,-1631250066191350552244124665079294302⟩,⟨-5499431618651294702703508293980460723,-5256537950758901514795116191072718345⟩,⟨-4127043723280312247375843306747495083,-3992211053297728554348666649547957752⟩,⟨-1115439672563009240462972115700402715,-1074686086069563461795457769957564238⟩,⟨-91305935235803370023479507225453606,-87044844278047347582205765965378474⟩]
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
end MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P111
