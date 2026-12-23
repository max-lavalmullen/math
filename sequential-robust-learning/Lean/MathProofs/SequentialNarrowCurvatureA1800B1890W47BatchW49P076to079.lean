import MathProofs.SequentialNarrowCurvatureReplayW47
import MathProofs.SequentialNarrowObsCacheN5W40Certified



open Set
namespace MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P076
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1800 1000).hull (ratio 1890 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : NarrowCurvTimeW47 := (⟨3,by decide⟩,⟨8,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨114108551077061220793215603747022240104,114108551077061220793215603747022240105⟩,⟨205395391938710197427788086744640032186,215665161535645707299177491081872033799⟩,⟨252294006431382359173799699884666172869,252408114982459420394592915488413195113⟩,⟨28370332458146077631357549410149714565,28383163906566767851905427089665838367⟩⟩
def K : DyadicBox := ⟨975304646467729513822956268442348960005,976016443390021200148884559870555668037⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-2556114403216796715981503869917442,-2492375189444756659084559053598717⟩
def obs : Array DyadicBox := #[⟨-157649248847361358793070158772835522,-147461347129730025139797761662720115⟩,⟨-530754846463176638778585241973147752,-517582199973589913079658931182794824⟩,⟨-353901559767363072614026558079940946,-350073424090983837318693594620721973⟩,⟨-82940847447899145242088669143988596,-81990848661493243197894674396189862⟩,⟨-7966280474857904869788607316675484,-7847193565382229978235625766804752⟩]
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
end MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P076



open Set
namespace MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P077
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1800 1000).hull (ratio 1890 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : NarrowCurvTimeW47 := (⟨3,by decide⟩,⟨8,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨150555512083668695233853535366575257694,150555512083668695233853535366575257695⟩,⟨270999921750603651420936363659835463848,284549917838133833991983181842827237044⟩,⟨332878237216991485162050166695497894761,333028792729075153857284020230864470022⟩,⟨65162814456055053965655648385439043261,65192286556668376016295926833374565221⟩⟩
def K : DyadicBox := ⟨1195562390267125662752534142064650008263,1196655377258789227637565643611284935589⟩
def mask : ℕ := 1267650600228229392700610183167
def R : DyadicBox := ⟨-7873522473363720482892078725065366,-7606738345678186448050303797051435⟩
def obs : Array DyadicBox := #[⟨-484860237526413032299661559825993110,-445072555064998459867402328961073812⟩,⟨-1641332252959415688894882205173511548,-1589059688778495672719869902487983948⟩,⟨-1098384069375289974135806621244890724,-1076134375325019790014945651398614718⟩,⟨-245071676904204518801298211328102458,-241613837808401883315177159328710084⟩,⟨-20953084846171136999385928165671234,-20446352580477255164252260473423079⟩]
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
end MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P077



open Set
namespace MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P078
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1800 1000).hull (ratio 1890 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : NarrowCurvTimeW47 := (⟨3,by decide⟩,⟨9,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨113557356558832730285986307466089282310,113557356558832730285986307466089282311⟩,⟨204403241805898914514775353438960708157,214623403896193860240514121110908743568⟩,⟨251075315351579166662315725807523403187,251188872708137999392601712114989492473⟩,⟨27961191595631180495387446752140161929,27973837996171945389324754507342396291⟩⟩
def K : DyadicBox := ⟨972724545501749483163606751316620615137,973432126401627887005337060433442330830⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-1086169230645060865163607613179025,-1059176336321480589377879473082163⟩
def obs : Array DyadicBox := #[⟨-154347409498527793474095904011350732,-144411032166697135115724839396302651⟩,⟨-519718343665664200317246923395279937,-506862940269518565475740746569975928⟩,⟨-346717460670922767428231706779785877,-342969270569047550824760054535939680⟩,⟨-81357331049121635692163367852434877,-80429056830066541732185583047520535⟩,⟨-7830967966655980610375627407757296,-7714797159135647259053478366122890⟩]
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
end MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P078



open Set
namespace MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P079
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1800 1000).hull (ratio 1890 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : NarrowCurvTimeW47 := (⟨3,by decide⟩,⟨9,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨151106706601897185741082831647508215488,151106706601897185741082831647508215489⟩,⟨271992071883414934333949096965514787878,285591675477585681050646551813790527275⟩,⟨334096928296794677673534140772640664443,334248035003396574859275223604288172662⟩,⟨65881135071850510442918584301865871744,65910932057409918181698737438139895210⟩⟩
def K : DyadicBox := ⟨1199766064399278868045534162332048530071,1200866707940521182893546862211467329664⟩
def mask : ℕ := 1267650600228229392700610183167
def R : DyadicBox := ⟨-3463458663550394868617885003910814,-3345674657932183873510727067875314⟩
def obs : Array DyadicBox := #[⟨-491463004086939420638129710210372003,-450999884385169809863293569714005010⟩,⟨-1664002924985616554942394309252760228,-1610795268534564097421269848240302464⟩,⟨-1114108317538565866778765896254170062,-1091445586527444080932740835123032508⟩,⟨-248559483645786230604674932536369162,-245044590270376840420073430751948435⟩,⟨-21223069782862062706735994227615770,-20706349292188672563551900891148851⟩]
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
end MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P079
