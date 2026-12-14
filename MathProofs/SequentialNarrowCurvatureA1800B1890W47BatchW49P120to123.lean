import MathProofs.SequentialNarrowCurvatureReplayW47
import MathProofs.SequentialNarrowObsCacheN5W40Certified



open Set
namespace MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P120
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1800 1000).hull (ratio 1890 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : NarrowCurvTimeW47 := (⟨6,by decide⟩,⟨0,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨244312785790481574091792705309585366245,244312785790481574091792705309585366246⟩,⟨439763014422866833365226869557253659240,461751165144010175033488213035116342206⟩,⟨540175569382754760316953671439493244767,540419882168545241891045464144802830137⟩,⟨278450780787498471668197717824112543191,278576719630007516657645116158723177549⟩⟩
def K : DyadicBox := ⟨2611986479650961247112939205513926890682,2616223577744287312080301275305145737004⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-138210571064445284690967591496887018,-131075935304885146884253371781010759⟩
def obs : Array DyadicBox := #[⟨-2586867295574219572967629176651276723,-2318722840397963995907931367777965314⟩,⟨-6799739159783730079525719817887698438,-6533246687994970441420730584863759982⟩,⟨-5168828227131289269434157558802996054,-4933117917877666179336400351848248152⟩,⟨-1592124754612280810592989347346710953,-1528899955410648412897732780703217452⟩,⟨-138758829811752143116727759296316132,-131606832303194131370311691509907243⟩]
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
end MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P120



open Set
namespace MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P121
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1800 1000).hull (ratio 1890 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : NarrowCurvTimeW47 := (⟨6,by decide⟩,⟨0,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨247206188650873984244192838758524272524,247206188650873984244192838758524272525⟩,⟨444971139571573171639547109765343690542,467219696550151830221524465253610875073⟩,⟨546572883107082379163910366495097166550,546820089295733253148154559333855690826⟩,⟨288461507709956617852186585884391607812,288591974244425164490744788772625163501⟩⟩
def K : DyadicBox := ⟨2691588463871384145403894707729248228327,2696027918038300555672552567425927144920⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-142338216650315771411508076509326549,-134943876848395542531047629917162636⟩
def obs : Array DyadicBox := #[⟨-2707371059747082703299758736549988532,-2427942908670171960322783404028928295⟩,⟨-6968271300564552656085290169162622191,-6703768919690425047079701385449207328⟩,⟨-5288913077899845878414958716980631796,-5038273671415693318464188396854723327⟩,⟨-1661770509582372713766074877070989778,-1592621103428695277469977317031922946⟩,⟨-146381668260888021442680932556533986,-138774236176325320109630746619458636⟩]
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
end MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P121



open Set
namespace MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P122
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1800 1000).hull (ratio 1890 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : NarrowCurvTimeW47 := (⟨6,by decide⟩,⟨1,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨241453292299701138054072239997143725027,241453292299701138054072239997143725028⟩,⟨434615926139462048497330031994858705048,456346722446435150922196533594601640304⟩,⟨533853229274639216237553722633684776034,534094682566938917375607794873681919763⟩,⟨268787610953101274182141018278932142731,268909179298172780864267721588872862842⟩⟩
def K : DyadicBox := ⟨2536511272460336273441598272279033677711,2540558536680487958182583366903897168025⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-131033703172930083213731435627488030,-124275963081334023869800487096469044⟩
def obs : Array DyadicBox := #[⟨-2473072639475143326292749767719471171,-2215730072296204567174365612868662559⟩,⟨-6633368131272159098386534878941541898,-6366249294589553835064998204738888008⟩,⟨-5045670646366510826809140578448667443,-4824422346690702206522946563328272941⟩,⟨-1527521099935403485646648401976706986,-1464525743202900998778063160601040791⟩,⟨-131585806624350250380115211531786540,-124866274781017066273517570328148587⟩]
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
end MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P122



open Set
namespace MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P123
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1800 1000).hull (ratio 1890 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : NarrowCurvTimeW47 := (⟨6,by decide⟩,⟨1,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨250065682141654420281913304070965913741,250065682141654420281913304070965913742⟩,⟨450118227854977956507443947327738644733,472624139247726854332816144694125576973⟩,⟨552895223215197923243310315300905635281,553145288897339577663592228604976601198⟩,⟨298587854620579777939550727843788367708,298722901140082527726045323378769728354⟩⟩
def K : DyadicBox := ⟨2773603681154813744427870408424479302783,2778253859266823819438201733341825562272⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-143007595789218622555365496055455959,-135539231011281688359464154277301488⟩
def obs : Array DyadicBox := #[⟨-2831976651753387527905971156687650033,-2541025718721988793646952224498803888⟩,⟨-7135233230601951404809983088105254371,-6874121978462464293564156072839743801⟩,⟨-5402689231106481479725835522636529951,-5137074350256100939478169265725642248⟩,⟨-1731862058015832604599333880153296264,-1656441349182507106267086669625897681⟩,⟨-154290242889427178050536033300009904,-146215699741566516626872142251540883⟩]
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
end MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P123
