import MathProofs.SequentialNarrowCurvatureReplayW47
import MathProofs.SequentialNarrowObsCacheN5W40Certified



open Set
namespace MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P112
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1800 1000).hull (ratio 1890 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : NarrowCurvTimeW47 := (⟨5,by decide⟩,⟨6,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨192087184824173780600372231739091832617,192087184824173780600372231739091832618⟩,⟨345756932683512805080670017130365298710,363044779317688445334703517986883563649⟩,⟨424704765646248228907423004375132041916,424896852831072402688023376606871133752⟩,⟨135333410869649069728643943162799317269,135394620010702732808575487234786110274⟩⟩
def K : DyadicBox := ⟨1614474445015820002992938327381651658913,1616389657039609943600528586723184210686⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-37978286165812641006282003159034455,-36358288646597092720978174797155698⟩
def obs : Array DyadicBox := #[⟨-1121751810503013206907126073218886964,-1009472496164128716990442531443223515⟩,⟨-3738921848641166732100386734268869586,-3583338717820170067717843450116319779⟩,⟨-2666658358186866313970114780914700467,-2597607345222572349811687178108582992⟩,⟨-630677734847286924922435433009886879,-619341507067159572658110506007573776⟩,⟨-50874721945418616769343985202117872,-48967151528385018221729052478022722⟩]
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
end MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P112



open Set
namespace MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P113
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1800 1000).hull (ratio 1890 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : NarrowCurvTimeW47 := (⟨5,by decide⟩,⟨6,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨223813485856973230299307844010847092495,223813485856973230299307844010847092496⟩,⟨402864274542551814538754119219524766490,423007488269679405265691825180501004818⟩,⟨494851617229767812191769643107982921506,495075430715624785422068950951993768602⟩,⟨214076308203059525078810673086815230266,214173131499397408174730533183190994738⟩⟩
def K : DyadicBox := ⟨2133029194856904663128833492528140120072,2136097805216576874658120471178067240331⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-59844026196110218496459836404593059,-56915941772510409541126282185094593⟩
def obs : Array DyadicBox := #[⟨-1874220270827270502776357248088552294,-1676872797339944163826086134446888119⟩,⟨-5602682221775626848829001032044343456,-5355960324287286269518810302935836125⟩,⟨-4214069997609944833323619073340372533,-4072423554092041841792283177302716852⟩,⟨-1149711283671750327260786458077976862,-1106981060232266326113243729367911040⟩,⟨-94410120703019396482012046329328549,-89960122757310810511840459280499466⟩]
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
end MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P113



open Set
namespace MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P114
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1800 1000).hull (ratio 1890 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : NarrowCurvTimeW47 := (⟨5,by decide⟩,⟨7,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨190704930316566272418843470578665851048,190704930316566272418843470578665851049⟩,⟨343268874569819290353918247041598531885,360432318298310254871614159393678458483⟩,⟨421648600929928028318062913449430196667,421839305860244594590481756920008862521⟩,⟨132432816594836652297867085913863205230,132492713843409622289860693822462871995⟩⟩
def K : DyadicBox := ⟨1596542488245581507481614084068619689083,1598420275058304278980164499005525609927⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-27918456368858821613101180815855135,-26753002611411262530464774308522045⟩
def obs : Array DyadicBox := #[⟨-1095486820266619143983969389667526408,-986325747737732831536628678904374038⟩,⟨-3659767740854207470041001010066113923,-3508475663404389971537905814077331289⟩,⟨-2601644813372264936731723110743326943,-2538005707039057049222521000954754199⟩,⟨-612059926746636423811460121812560725,-603255845052800063106036164798189837⟩,⟨-49483178259657156811781251407880203,-47650267873522637671460933786468246⟩]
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
end MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P114



open Set
namespace MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P115
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1800 1000).hull (ratio 1890 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : NarrowCurvTimeW47 := (⟨5,by decide⟩,⟨7,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨225195740364580738480836605171273074064,225195740364580738480836605171273074065⟩,⟨405352332656245329265505889308291533314,425619949289057595728781183773706109983⟩,⟨497907781946088012781129734033684766755,498132977686452593519610570638856039832⟩,⟨218067209920512873260107763583247962792,218165838237980314632002882427021480648⟩⟩
def K : DyadicBox := ⟨2161158349438673276358210652278666437233,2164293081431264890378933059321471719208⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-45805596711483486939182216881582384,-43551677212959540259414218218601976⟩
def obs : Array DyadicBox := #[⟨-1915414619817838078392056674229242433,-1713735502732459435982548660298443622⟩,⟨-5683945222291806556986916712014098192,-5434390834178702199935369896957504125⟩,⟨-4282321766480332048861492178928505673,-4135153127817404706613531458557487124⟩,⟨-1177190018785867611581921357598324195,-1132848739880827185992926455943810976⟩,⟨-96925298412056771646980228760271708,-92321904665560625737652811117965870⟩]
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
end MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P115
