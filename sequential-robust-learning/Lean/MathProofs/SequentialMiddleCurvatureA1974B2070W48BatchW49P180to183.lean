import MathProofs.SequentialMiddleCurvatureReplayW48
import MathProofs.SequentialMiddleObsCacheN5W40Certified



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P180
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1974 1000).hull (ratio 2070 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨9,by decide⟩,⟨0,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨292696561170649959746932560916506630052,292696561170649959746932560916506630053⟩,⟨577783011750863020540444875249184087722,605881881623245416676150401097168724210⟩,⟨647152096748307061000467892186396159044,647444793309477710960214824747312665678⟩,⟨478809449382859218403935332402748931457,479026007252322293581865651413333621170⟩⟩
def K : DyadicBox := ⟨4520296778466372528228080107742372734638,4529876826503921123496674296589729250781⟩
def mask : ℕ := 1267650600227846594441749331967
def R : DyadicBox := ⟨-174330243666248352848539429853919454,-158158050042313320711444535130568830⟩
def obs : Array DyadicBox := #[⟨-5612654049308486266280806484472209414,-4884345889956579656510146908589849038⟩,⟨-10925845824871577497549278993002578732,-10040399303112050653949757292020245389⟩,⟨-5712389095467564900776732318901889789,-5221828271925672135649608192247945955⟩,⟨-2493559743719041457039199264298091088,-2313143658965847230214797943390930028⟩,⟨-363114743640382499678087418535633266,-318678604529771771422864068664509794⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P180



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P181
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1974 1000).hull (ratio 2070 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨9,by decide⟩,⟨0,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨295063890783698295326169033738365735189,295063890783698295326169033738365735190⟩,⟨582456120407020434973857672599533961262,610782253922255471325169899838417071844⟩,⟨652386262522756930966159733595526640502,652681326413540629261485902629265006241⟩,⟨490521499355211271442089924144301238549,490743354397886627060109865313068448524⟩⟩
def K : DyadicBox := ⟨4655034194477258784334784824527059170519,4665023766587570862393298764799507334210⟩
def mask : ℕ := 1267650600227846594476109070335
def R : DyadicBox := ⟨-177671223787410942240237665357028720,-161180179334984260169122315152115561⟩
def obs : Array DyadicBox := #[⟨-5791791342166046639958076255241870900,-5033882895996638874427000251756260230⟩,⟨-11175707626788724390717626032643059763,-10294496112850977340852335511000286649⟩,⟨-5715273402600996520427691270148106010,-5223650691927264917712952952635783541⟩,⟨-2525419659294219043669569660488748385,-2334617176818450451623367110940790825⟩,⟨-380549382641098481548818233030557759,-327004956752111373495230945577014998⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P181



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P182
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1974 1000).hull (ratio 2070 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨9,by decide⟩,⟨1,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨290356975587284148443343089297236196329,290356975587284148443343089297236196330⟩,⟨573164669809298909027159258272744251553,601038939465678187277720194845278926404⟩,⟨641979273023485252208231570436189230083,642269629999072536356674913525486466283⟩,⟨467419304413986378606441816682351049115,467630710702730831966281907960814346748⟩⟩
def K : DyadicBox := ⟨4391991304769051762676057001475845388296,4401184764870606668430373617306383898007⟩
def mask : ℕ := 1267650600227851098041376702463
def R : DyadicBox := ⟨-166726032917613393228791573946989177,-151887167654970993153447285693629177⟩
def obs : Array DyadicBox := #[⟨-5438762587278534558085558651770004466,-4738475058520646103869986763456085250⟩,⟨-10661013000530454510390120804120808663,-9820801993145903831465568312668531184⟩,⟨-5675324363858798515282414108060996987,-5247012502438982138602251886562191743⟩,⟨-2461765040775901759921140244195568926,-2287990110728307748734736404329317216⟩,⟨-351854526563416122692797785116228899,-306007192887854849943372854651075836⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P182



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P183
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1974 1000).hull (ratio 2070 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨9,by decide⟩,⟨1,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨297403476367064106629758505357636168913,297403476367064106629758505357636168914⟩,⟨587074462348584546487143289575973797434,615625196079822700723600106090306869653⟩,⟨657559086247578739758396055345733569466,657856489723945803865025813851091205639⟩,⟨502282416195020122797735747838998999218,502509590512611719415916541935714964402⟩⟩
def K : DyadicBox := ⟨4793252012370615082909775480439709392247,4803665364190543119927063127998826739593⟩
def mask : ℕ := 1267650600227845469263396995071
def R : DyadicBox := ⟨-176987239402860110583970688992872386,-160154173660032336868191912485229887⟩
def obs : Array DyadicBox := #[⟨-5971868248135859109442462080075537916,-5183422121375162006885741260163705617⟩,⟨-11433509367184778469063830414425313796,-10551219613622001864026041922193148473⟩,⟨-5754648794437429076021994437057431015,-5187526685080616871826559798050885278⟩,⟨-2554551654070602255029410137496041847,-2353370051490837908499049271416986847⟩,⟨-387461983335101799917832243788696832,-343964655881318804600241031635921315⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P183
