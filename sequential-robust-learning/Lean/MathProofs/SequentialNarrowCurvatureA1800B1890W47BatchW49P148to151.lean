import MathProofs.SequentialNarrowCurvatureReplayW47
import MathProofs.SequentialNarrowObsCacheN5W40Certified



open Set
namespace MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P148
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1800 1000).hull (ratio 1890 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : NarrowCurvTimeW47 := (⟨7,by decide⟩,⟨4,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨271544313991537973374804279087444176699,271544313991537973374804279087444176700⟩,⟨488779765184768352074647702357399518057,513218753444006769678380087475269493964⟩,⟨600384478235290459131692261062339074681,600656022549281997105067065341426518861⟩,⟨382324379638837431130745141075860224188,382497298851699863256991520605971422852⟩⟩
def K : DyadicBox := ⟨3513602916654931162710268813366883897648,3520246925245751665390890464492614689881⟩
def mask : ℕ := 1267650600228229401496692708863
def R : DyadicBox := ⟨-140068831583393718448695108648544628,-128201331808168233863517073853951134⟩
def obs : Array DyadicBox := #[⟨-4156878879044594113722610020768151870,-3387198709922501277782010253304187611⟩,⟨-8612194240531333417523838070334512625,-8077913531852562831853273353298326955⟩,⟨-6065224200807306278245918692476102775,-5688953177012354525502383697067185747⟩,⟨-2269927878743222490949132581964598733,-2154824720222016216891695331406689980⟩,⟨-227040525771441665775928800982912572,-215058509463919683935403178801920156⟩]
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
end MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P148



open Set
namespace MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P149
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1800 1000).hull (ratio 1890 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : NarrowCurvTimeW47 := (⟨7,by decide⟩,⟨4,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨295592964210026132397486733298836175726,295592964210026132397486733298836175727⟩,⟨532067335578047038315476119937905116306,558670702356949390231249925934800372125⟩,⟨653556043868367778730843167323726784529,653851636832577804863240654057025620709⟩,⟨493164867659662775748079240385692103164,493387918255619203959634228735029820091⟩⟩
def K : DyadicBox := ⟨4685843073175020006105556857061061084976,4695926787441830215093574526616183845947⟩
def mask : ℕ := 1267650600228229401485428913663
def R : DyadicBox := ⟨-170449513083069017011641263810467941,-154713605148702976814066884279992352⟩
def obs : Array DyadicBox := #[⟨-5929977941510860978877639743876880766,-4932435167165138907958756905693370461⟩,⟨-10509988393367611615129240930512062292,-9799423728581293322463926355653756425⟩,⟨-6326473642314890275278249520979155799,-5869777047056330152233519302238614467⟩,⟨-2851001764689903062000332477504742345,-2635244617351306319255182467974711956⟩,⟨-340537739723771863276940482322725528,-324656902368637803367467880392008747⟩]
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
end MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P149



open Set
namespace MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P150
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1800 1000).hull (ratio 1890 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : NarrowCurvTimeW47 := (⟨7,by decide⟩,⟨5,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨269459550898622244241885875601208979952,269459550898622244241885875601208979953⟩,⟨485027191617520039635394576082176163912,509278551198396041617164304886284972112⟩,⟨595775067036853782018809670954273054673,596044526587752404263051556829874263657⟩,⟨373586003976843485666125623407321091137,373754970961907639210072310708726482867⟩⟩
def K : DyadicBox := ⟨3430938474603526127331168037386720031305,3437352125106265565906679903197193781408⟩
def mask : ℕ := 1267650600228229401496691627519
def R : DyadicBox := ⟨-119197846373292305005637088392505528,-108115224267347759209401724897574266⟩
def obs : Array DyadicBox := #[⟨-4059795814029607480488994521242951160,-3244323969396921935840189838583075157⟩,⟨-8537188456529751400777471922522060853,-7881194831159294759984925122866665978⟩,⟨-6017659973981741229063691636891180119,-5651350801516711428961655778180055365⟩,⟨-2215828427774364806812794498504224919,-2108091611073870339583575422035453907⟩,⟨-218862289384067963495272603223161034,-207276099058353958907205046489782817⟩]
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
end MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P150



open Set
namespace MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P151
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1800 1000).hull (ratio 1890 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : NarrowCurvTimeW47 := (⟨7,by decide⟩,⟨5,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨297677727302941861530405136785071372474,297677727302941861530405136785071372475⟩,⟨535819909145295350754729246213128470452,562610904602560118292465708523784893978⟩,⟨658165455066804455843725757431792804539,658463132794107397705256162568577875915⟩,⟨503673238767805520903028116735859913381,503901042132241434752373674454872061703⟩⟩
def K : DyadicBox := ⟨4809793383556909208203485554500659216837,4820257696114215430232643331629234000802⟩
def mask : ℕ := 1267650600228229401485428913663
def R : DyadicBox := ⟨-149503100522848019886768643901249647,-135413345173082201682269341974884293⟩
def obs : Array DyadicBox := #[⟨-6114939640185566710904201882388377889,-5082737258787649327145750473598303646⟩,⟨-10705786012050730950935074625336286887,-9967422652865594652245667242402727551⟩,⟨-6324708670931628790484676326617751567,-5865184611404431597275899374507687876⟩,⟨-2903504440720794751666762834345982995,-2661540988076140472754967595519814360⟩,⟨-352048640386848476173282776359584483,-335969859641600234526721492976376510⟩]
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
end MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P151
