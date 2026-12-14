import MathProofs.SequentialNarrowCurvatureReplayW47
import MathProofs.SequentialNarrowObsCacheN5W40Certified



open Set
namespace MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P072
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1800 1000).hull (ratio 1890 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : NarrowCurvTimeW47 := (⟨3,by decide⟩,⟨6,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨116468881063965233164066763420921118960,116468881063965233164066763420921118961⟩,⟨209643985915137419695320174157658014127,220126185210894290680086182865540914837⟩,⟨257512696032427130525751613923656594020,257629164913491095758915680687077515142⟩,⟨30167516716268052093845028549761058955,30181161002435518422245682113103329903⟩⟩
def K : DyadicBox := ⟨986573908299152078382994332431447365057,987304192092753536039801982826375008364⟩
def mask : ℕ := 1267650600228229400397191577599
def R : DyadicBox := ⟨-5727179187593805002685413235575832,-5569933449520101250313209197887627⟩
def obs : Array DyadicBox := #[⟨-172322216422523358844428619837745789,-161002456993360215846871841254795202⟩,⟨-579832497018533407265488129280270581,-565230605020036268934715485896838431⟩,⟨-387225156164538115259046420793260994,-380338363826415187173054082938189290⟩,⟨-89968288198990777068983485593585028,-88920840621885641233517022557960054⟩,⟨-8563213664419398109404786048587674,-8430944186682764806964663514094377⟩]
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
end MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P072



open Set
namespace MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P073
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1800 1000).hull (ratio 1890 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : NarrowCurvTimeW47 := (⟨3,by decide⟩,⟨6,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨148195182096764682863002375692676378838,148195182096764682863002375692676378839⟩,⟨266751327774176429153404276246817481908,280088894162885250611074490059158356006⟩,⟨327659547615946713810098252656507473610,327807742798043478492961255032200149993⟩,⟨62145846327332118587780665985209718890,62173953901428605299037011831426457801⟩⟩
def K : DyadicBox := ⟨1177898178876267005840579684926727630092,1178959139350484228644985132327477124524⟩
def mask : ℕ := 1267650600228229392700610183167
def R : DyadicBox := ⟨-15204177077248168019736687418253599,-14697012329186934551816172505700697⟩
def obs : Array DyadicBox := #[⟨-457132737178345365931338875171917992,-420153060996387550939788023927507851⟩,⟨-1546172187160441797463318947270367230,-1497768828290212520761925162992073299⟩,⟨-1032660867083771022704729863190222935,-1012108220222965370430220457370637478⟩,⟨-230541801856332119873405739169904280,-227321234622169113207582568999510616⟩,⟨-19826408374976044366714549991628299,-19360627501976981964044628085204010⟩]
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
end MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P073



open Set
namespace MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P074
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1800 1000).hull (ratio 1890 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : NarrowCurvTimeW47 := (⟨3,by decide⟩,⟨7,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨115086626556357724982538002260495137391,115086626556357724982538002260495137392⟩,⟨207155927801443904968568404068891247303,217513724191516100216996824272335809671⟩,⟨254456531316106929936391522997954748771,254571617942663287661374061000215243912⟩,⟨29106127868825296131637886479020730932,29119292105762801919123928037808166817⟩⟩
def K : DyadicBox := ⟨979930742985266227950475296633717122322,980650114673061189943830982654432106248⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-4092057628390305708284552470920321,-3989401534749531646774988260070231⟩
def obs : Array DyadicBox := #[⟨-163624046925001540400670179932640014,-152978000856689830724374213829322638⟩,⟨-550732426140691313274026325864877925,-536981624193670217838546230011464603⟩,⟨-366906651784877355077904414179553903,-362933618504414452491202225596986466⟩,⟨-85804025739075694817504608634891430,-84814524894908735865622992023695062⟩,⟨-8210174292966777255603558096470815,-8085763663254345456673541285499465⟩]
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
end MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P074



open Set
namespace MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P075
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1800 1000).hull (ratio 1890 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : NarrowCurvTimeW47 := (⟨3,by decide⟩,⟨7,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨149577436604372191044531136853102360407,149577436604372191044531136853102360408⟩,⟨269239385887869943880156046335584248732,282701355182263441074163848652363461172⟩,⟨330715712332266914399458343582209318859,330865289768871286590502874719062421223⟩,⟨63901067183728194118500683758902441768,63929968616194828308513574163135323927⟩⟩
def K : DyadicBox := ⟨1188176854480019411309929099321964670438,1189256421971337950375526547616152641649⟩
def mask : ℕ := 1267650600228229392700610183167
def R : DyadicBox := ⟨-11855700626540060708172383874777886,-11456582581526057084417330007839290⟩
def obs : Array DyadicBox := #[⟨-473262771549912955892311414657837182,-434655220989061421971087568140298032⟩,⟨-1601520508965434679806704652802945716,-1550877697068343584614657557423928510⟩,⟨-1070833129550572729118493909002437896,-1049300588425469418505342813208786060⟩,⟨-238971522064202705220191299660188169,-235613389495923013586475351883196910⟩,⟨-20480466784443733262520732001791794,-19991057606250302440586069196088806⟩]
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
end MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P075
