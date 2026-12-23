import MathProofs.SequentialMiddleCurvatureReplayW48
import MathProofs.SequentialMiddleObsCacheN5W40Certified



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P216
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1974 1000).hull (ratio 2070 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨10,by decide⟩,⟨8,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨309904866194556384671142062340507058284,309904866194556384671142062340507058285⟩,⟨611752205868054303340834431060160933052,641503073022731716269264069044849610651⟩,⟨685199659156164166507895099834861105865,685509564022358722892566241897201612927⟩,⟨568322747918766970624610278443133012612,568579791224021953424530952472279612809⟩⟩
def K : DyadicBox := ⟨5626418867884379349313910256438883624094,5639459953465467245599023489014478571235⟩
def mask : ℕ := 1267650600228229049287909572607
def R : DyadicBox := ⟨-53263814616384657696162145986378842,-47970552098575736804795776455685025⟩
def obs : Array DyadicBox := #[⟨-6922029194598616163529386783480313388,-6053908594404059113375783021722478380⟩,⟨-13111401435063148391946203818404912543,-11933539544808875649150943002604646405⟩,⟨-5697252535691555891810602040017391443,-5188561738152484168593619610502961190⟩,⟨-2666156433191203939375280334531820213,-2409230607490443992645035874877232395⟩,⟨-464309561017706050957834763053952028,-407739352484950416004041722087999808⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P216



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P217
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1974 1000).hull (ratio 2070 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨10,by decide⟩,⟨8,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨339725107018144318304391279120141345403,339725107018144318304391279120141345404⟩,⟨670617361253816884332868384983159015825,703230971527558738890089947778692584987⟩,⟨751132211617117087771009118134632514685,751471936724135232089313509413752656034⟩,⟨748674058238224063872254192293205632251,749012671561714893390061634261678362084⟩⟩
def K : DyadicBox := ⟨8468896126480697243982643195372004223211,8491666809145400161375638783368905550213⟩
def mask : ℕ := 1267650600228229400391554433023
def R : DyadicBox := ⟨-68252125142627494452803918218629680,-59285898669089513644185239919976333⟩
def obs : Array DyadicBox := #[⟨-9433158611448314752008199835753354776,-8070599852719947574902983058266958364⟩,⟨-18691552051370652605926116965173773903,-16132765917485434247881131225219967001⟩,⟨-5624223311211188645390169828153274044,-5126266002785664890433029399977017167⟩,⟨-2593581339658405306631791720025048744,-2234051417770089747695446948335942237⟩,⟨-640092454560397707898592115390986115,-560549308744068325990747469037717143⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P217



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P218
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1974 1000).hull (ratio 2070 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨10,by decide⟩,⟨9,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨309453888861460346983409001747016456453,309453888861460346983409001747016456454⟩,⟨610861976612522724945249369448610485038,640569549943222918255656633616324064860⟩,⟨684202548272688827180317302862653385217,684512002161550287527300711864400401677⟩,⟨565845266141313116651878253799690083717,566101188921114705578450790323344398557⟩⟩
def K : DyadicBox := ⟨5593342488824260793366174233986966346856,5606277001418545038299960764104337040946⟩
def mask : ℕ := 1267650600228227923388002598911
def R : DyadicBox := ⟨-23100794264321787137952762770378756,-20672667044145656635893654035531382⟩
def obs : Array DyadicBox := #[⟨-6942538769223723295581312326836740871,-5974620590657521415623420589500839410⟩,⟨-13045656061199791128284382441768532291,-11879501334626072613847790232298755172⟩,⟨-5739928860869394736400807408730076903,-5152170375453531634786923414030799639⟩,⟨-2663512257395144410309410572357554304,-2408562282252433033094725994319181107⟩,⟨-461393904207945238161451965903458222,-405429885970693601795847986212865505⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P218



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P219
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1974 1000).hull (ratio 2070 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨10,by decide⟩,⟨9,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨340176084351240355992124339713631947235,340176084351240355992124339713631947236⟩,⟨671507590509348462728453446594709463841,704164494607067536903697383207218130779⟩,⟨752129322500592427098586915106840235336,752469498584943667454579039446553867287⟩,⟨751659561142969114899386988038195204484,751999524761758336570530989389637174286⟩⟩
def K : DyadicBox := ⟨8523888460912999635916050142993661897265,8546857054928519181494179861985041108904⟩
def mask : ℕ := 1267650600228229398192531177471
def R : DyadicBox := ⟨-29755820968863615067496250406614092,-25768882763211755699024548114909324⟩
def obs : Array DyadicBox := #[⟨-9471847497842362511758812962552122977,-8098975602756803514685239304068798384⟩,⟨-18791495889953252228243427343417561736,-16210606694152259319796911187802536715⟩,⟨-5670215544709249496738213504266545299,-5085223712468066680195009573397044906⟩,⟨-2588855333088259666094133118964875959,-2228418342729238095698664273646004192⟩,⟨-642783644421531753132463155393276157,-562263953421145167535868667133131001⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P219
