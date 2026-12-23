import MathProofs.SequentialMiddleCurvatureReplayW48
import MathProofs.SequentialMiddleObsCacheN5W40Certified



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P180
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1890 1000).hull (ratio 1974 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨9,by decide⟩,⟨0,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨292696561170649959746932560916506630052,292696561170649959746932560916506630053⟩,⟨553196500612528423921702540132197530797,577783011750863020540444875249184087726⟩,⟨647152096748307061000467892186396159044,647444793309477710960214824747312665678⟩,⟨478809449382859218403935332402748931457,479026007252322293581865651413333621170⟩⟩
def K : DyadicBox := ⟨4520296778466372528228080107742372734638,4529876826503921123496674296589729250781⟩
def mask : ℕ := 1267650600228229401314166921215
def R : DyadicBox := ⟨-174982719466775291279890599599705219,-159861076170374931384741730710527302⟩
def obs : Array DyadicBox := #[⟨-5792360832497231737138352742065472349,-4783668860154405061115281310904623158⟩,⟨-10487977079772434394028238225194541820,-9891234613302576838530418393387523678⟩,⟨-5933386056155273054157227373534685696,-5571652684179427484731421533436833832⟩,⟨-2650579479647303164333011092726601066,-2455225765438865128494903672519010863⟩,⟨-337231526563471028671170667850422146,-321888725474466375951200900074746768⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P180



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P181
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1890 1000).hull (ratio 1974 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨9,by decide⟩,⟨0,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨295063890783698295326169033738365735189,295063890783698295326169033738365735190⟩,⟨557670753581189778166459473765511239506,582456120407020434973857672599533961266⟩,⟨652386262522756930966159733595526640502,652681326413540629261485902629265006241⟩,⟨490521499355211271442089924144301238549,490743354397886627060109865313068448524⟩⟩
def K : DyadicBox := ⟨4655034194477258784334784824527059170519,4665023766587570862393298764799507334210⟩
def mask : ℕ := 1267650600227941170390406879231
def R : DyadicBox := ⟨-178181346971842229704817270936051403,-162942044379779788261329894833526849⟩
def obs : Array DyadicBox := #[⟨-5991448732565316530887604575076571833,-4941631927557714487195521409805985654⟩,⟨-10694587317602112382288089028092911564,-10135335987292556995929091753763123955⟩,⟨-5939719924697552769242374840616358872,-5565245506794760476114467101495443118⟩,⟨-2682650420853953648374867181767919442,-2493994467553359054005674392410814563⟩,⟨-353804485574418284045535159785579827,-331193022097666821119867557974311033⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P181



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P182
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1890 1000).hull (ratio 1974 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨9,by decide⟩,⟨1,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨290356975587284148443343089297236196329,290356975587284148443343089297236196330⟩,⟨548774683859967040557918438771776411061,573164669809298909027159258272744251557⟩,⟨641979273023485252208231570436189230083,642269629999072536356674913525486466283⟩,⟨467419304413986378606441816682351049115,467630710702730831966281907960814346748⟩⟩
def K : DyadicBox := ⟨4391991304769051762676057001475845388296,4401184764870606668430373617306383898007⟩
def mask : ℕ := 1267650600228229401451605874687
def R : DyadicBox := ⟨-167487489686404676308804664414286945,-153489779837088255249764717821434227⟩
def obs : Array DyadicBox := #[⟨-5600254442967182722209389407020647182,-4630583391309061649171779603162816755⟩,⟨-10242620459014207308863026531806632637,-9701493936816799472996452888050960047⟩,⟨-5929599641870415768883798134253237483,-5569061577293025305486574863313032062⟩,⟨-2605133929889565985139147662966106177,-2424357142448102962754017883195776974⟩,⟨-323410525952773574848724015141433749,-311143710204092267392819597302747945⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P182



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P183
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1890 1000).hull (ratio 1974 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨9,by decide⟩,⟨1,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨297403476367064106629758505357636168913,297403476367064106629758505357636168914⟩,⟨562092570333751161530243575125932359244,587074462348584546487143289575973797437⟩,⟨657559086247578739758396055345733569466,657856489723945803865025813851091205639⟩,⟨502282416195020122797735747838998999218,502509590512611719415916541935714964402⟩⟩
def K : DyadicBox := ⟨4793252012370615082909775480439709392247,4803665364190543119927063127998826739593⟩
def mask : ℕ := 1267650600227869112796368953343
def R : DyadicBox := ⟨-176800137813752020648240722515879414,-162423265566502216023997315398540385⟩
def obs : Array DyadicBox := #[⟨-6095643529980450584197399455397435095,-5187951194572691917356733029987617987⟩,⟨-10940547222246654222018890948164961099,-10351381153594316016068255484106027627⟩,⟨-5951041706069886085392749203557310038,-5547914623347159976932008437362968323⟩,⟨-2714461447858009672469011590783385084,-2528070765063957254671705125851140321⟩,⟨-372752438839819182967419892266016281,-338830577797163320802288381384436116⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P183
