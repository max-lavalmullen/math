import MathProofs.SequentialNarrowCurvatureReplayW47
import MathProofs.SequentialNarrowObsCacheN5W40Certified



open Set
namespace MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P140
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1800 1000).hull (ratio 1890 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : NarrowCurvTimeW47 := (⟨7,by decide⟩,⟨0,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨282121937670585847809945439468670723074,282121937670585847809945439468670723075⟩,⟨507819487807054526057901791043607301532,533210462197407252360796880595787666612⟩,⟨623771604189665309507789366665230968716,624053726127335895355599312104699639443⟩,⟨428766085852061930311524094683885533483,428960009907173672478105516707713613786⟩⟩
def K : DyadicBox := ⟨3975961256403280734521122696371290494468,3983925141935774666410597177511624020359⟩
def mask : ℕ := 1267650600228229401496535430655
def R : DyadicBox := ⟨-197500782480172660400224696633001871,-180748658151648825497918934573958965⟩
def obs : Array DyadicBox := #[⟨-4838883431615266165879155256550039030,-4040306090898919318415176940762674288⟩,⟨-9366812321915401903018127083722241504,-8801037297924407219257686732260587877⟩,⟨-6245484122735035743999276064682626533,-5824604617631940819075533421684163515⟩,⟨-2549157224567448590925572574259080508,-2374299514782893626980991572277997995⟩,⟨-272561467371678456427397899753943481,-258631068899842544477388586307114664⟩]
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
end MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P140



open Set
namespace MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P141
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1800 1000).hull (ratio 1890 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : NarrowCurvTimeW47 := (⟨7,by decide⟩,⟨0,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨285015340530978257962345572917609629352,285015340530978257962345572917609629353⟩,⟨513027612955760864332222031251697332832,538678993603548907548833132814282199478⟩,⟨630168917913992928354746061720834890497,630453933254523906612708407293752500130⟩,⟨442093938409356619601342360180403668652,442293890439392511333409905345568934907⟩⟩
def K : DyadicBox := ⟨4116097775537940316013095470919299268164,4124471616505828591291644254950311091377⟩
def mask : ℕ := 1267650600228229401496535430655
def R : DyadicBox := ⟨-202301283733402432284171783267516424,-184781877577840880280291719146169472⟩
def obs : Array DyadicBox := #[⟨-5058178763293016121617036801933320972,-4220289474681340031271467653615492440⟩,⟨-9595771561762606347187642117472847191,-9004532400658264355137252787404977342⟩,⟨-6276779956428896409999539442928306801,-5845910848261048891104286425225150338⟩,⟨-2621632147303644775388767601676922871,-2431616937951712779963622297509133164⟩,⟨-286212777959466483675882145417080365,-271791382892643425619824840031698762⟩]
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
end MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P141



open Set
namespace MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P142
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1800 1000).hull (ratio 1890 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : NarrowCurvTimeW47 := (⟨7,by decide⟩,⟨1,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨279262444179805411772224974156229081856,279262444179805411772224974156229081857⟩,⟨502672399523649741190004953481212347340,527806019499832228249505201155272964710⟩,⟨617449264081549765428389417859422499983,617728526525729570840161642833578729068⟩,⟨415860294597097986294938934348182911926,416048381568874150015560797276427228045⟩⟩
def K : DyadicBox := ⟨3843489667098183792652911795100194302023,3851070139231391823085043580892569059299⟩
def mask : ℕ := 1267650600228229401496661259775
def R : DyadicBox := ⟨-188293398828386803000124620451468243,-172640837849359389853741556315199023⟩
def obs : Array DyadicBox := #[⟨-4630104061666550388773393631967050391,-3868686518349902790779745300341769114⟩,⟨-9160815024104565514203664053112694573,-8593157353523593945244105255418968891⟩,⟨-6206936987245224859286039927986025157,-5796964470856515118440360487751827085⟩,⟨-2463038626759519167669998703985783149,-2326787467385640134347279860547749917⟩,⟨-259580763343049691754828796194959790,-246159018760024154557117428726604548⟩]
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
end MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P142



open Set
namespace MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P143
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1800 1000).hull (ratio 1890 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : NarrowCurvTimeW47 := (⟨7,by decide⟩,⟨1,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨287874834021758694000066038230051270570,287874834021758694000066038230051270571⟩,⟨518174701239165649200118868814092287025,544083436301123931660124812254796901380⟩,⟨636491258022108472434146010526643359230,636779132856130231128146076564873410504⟩,⟨455534164752273597388666877147894397254,455740195582102757767404401741810224672⟩⟩
def K : DyadicBox := ⟨4260923406479894461389661415098688305070,4269725468760128210754831746783402911615⟩
def mask : ℕ := 1267650600228229401496032114175
def R : DyadicBox := ⟨-202048757394634484214717741574055312,-184556840290482797714610631877205039⟩
def obs : Array DyadicBox := #[⟨-5282938637616539026610317248260591353,-4404430290198903553575661280220962793⟩,⟨-9814865476836580601530211715511270250,-9225588558487555997583201506298665849⟩,⟨-6300138012942130573905300262424364607,-5860539300629314697690702975382714405⟩,⟨-2682111159857652860055366465164770826,-2493703810274428269389732338411636363⟩,⟨-300216352058425978592803326367151054,-285340625853737965101748313645235399⟩]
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
end MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P143
