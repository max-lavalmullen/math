import MathProofs.SequentialCompactRiskA2700W50Scalar


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P252
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨12,by decide⟩,⟨6,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨241809484227301957038057196333776704337,241809484227301957038057196333776704338⟩,⟨652885607413715284002754430101197101709,652885607413715284002754430101197101714⟩,⟨534640769626564627011144461093980293288,534882579110791928968182518290314069996⟩,⟨483618968454603914076114392667553408674,483618968454603914076114392667553408676⟩⟩
def K : DyadicBox := ⟨1272872340767831517688506325275627959740,1274907530649439249803166956530112368674⟩
def obs : Array DyadicBox := #[⟨4635111673596483433698934934605387875,4652447735481754587560780874791564431⟩,⟨6147642268002190592931113367396821330,6160622730067614376625662749386748328⟩,⟨3176548869024614330948325093667374786,3180170241024429677321159953526884444⟩,⟨216563330277512299596589917586003838,216741528416185717549691656530486112⟩,⟨368887744115305158763650211182950186,369313896379266604122031366181639722⟩,⟨65880428355749391970884289874333799,66020269863640759157009316114438970⟩,⟨3974058364324375777606872115742137,3988367729394242487113808501470183⟩]
def chunk (j : Fin 7) : DyadicBox := obs[j.val]?.getD (integer 0)
theorem checked_T : shiftAffineDataW41 A B (compactRiskTimeBoxW50 p) = T := by decide +kernel
theorem checked_K : compactRiskCoeffW50 B W p = some K := by decide +kernel
theorem checked00 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 0 = some (chunk 0) := by decide +kernel
theorem checked01 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 1 = some (chunk 1) := by decide +kernel
theorem checked02 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 2 = some (chunk 2) := by decide +kernel
theorem checked03 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 3 = some (chunk 3) := by decide +kernel
theorem checked04 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 4 = some (chunk 4) := by decide +kernel
theorem checked05 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 5 = some (chunk 5) := by decide +kernel
theorem checked06 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 6 = some (chunk 6) := by decide +kernel
theorem chunks (j : Fin 7) :
    compactRiskChunkW50 T K NarrowObsCacheN7W40.table j = some (chunk j) := by
  fin_cases j
  · exact checked00
  · exact checked01
  · exact checked02
  · exact checked03
  · exact checked04
  · exact checked05
  · exact checked06

theorem checkedRow :
    compactRiskRowW50 (shiftAffineDataW41 A B (compactRiskTimeBoxW50 p)) K
      NarrowObsCacheN7W40.table p = some (row p) := by
  rw [checked_T, compactRiskRow_from_chunks_w50 _ _ _ _ _ chunks]
  decide +kernel

theorem checked : ∃ K, compactRiskCoeffW50 B W p = some K ∧
      compactRiskRowW50 (shiftAffineDataW41 A B (compactRiskTimeBoxW50 p)) K
        NarrowObsCacheN7W40.table p = some (row p) := ⟨K,checked_K,checkedRow⟩
#print axioms checked
end MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P252


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P253
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨12,by decide⟩,⟨6,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨258605761244666371584552520477647136038,258605761244666371584552520477647136039⟩,⟨698235555360599203278291805289647267302,698235555360599203278291805289647267306⟩,⟨571777338111957347573445622776077817779,572035943873202013945030175296555464919⟩,⟨517211522489332743169105040955294272076,517211522489332743169105040955294272078⟩⟩
def K : DyadicBox := ⟨1519984212613590285105269209257611621842,1522658918794155681035144375985553989726⟩
def obs : Array DyadicBox := #[⟨3598337256496924847820801523165619971,3614244270096978266219067969465115230⟩,⟨5888008691545375594156075987977666614,5902716308438237412183235383522342999⟩,⟨4292855519168580233578242258831237014,4298319765605858675138889108045008432⟩,⟨372302790087908536684355615702661125,372583906379647501089195318638374983⟩,⟨362076854264233404364552617738404497,362438712995210366951000671403163891⟩,⟨85952010238538118992428106772741637,86115298723549510745574480093117005⟩,⟨5547004713631550579656807725258360,5566304989168190387503902708214622⟩]
def chunk (j : Fin 7) : DyadicBox := obs[j.val]?.getD (integer 0)
theorem checked_T : shiftAffineDataW41 A B (compactRiskTimeBoxW50 p) = T := by decide +kernel
theorem checked_K : compactRiskCoeffW50 B W p = some K := by decide +kernel
theorem checked00 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 0 = some (chunk 0) := by decide +kernel
theorem checked01 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 1 = some (chunk 1) := by decide +kernel
theorem checked02 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 2 = some (chunk 2) := by decide +kernel
theorem checked03 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 3 = some (chunk 3) := by decide +kernel
theorem checked04 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 4 = some (chunk 4) := by decide +kernel
theorem checked05 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 5 = some (chunk 5) := by decide +kernel
theorem checked06 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 6 = some (chunk 6) := by decide +kernel
theorem chunks (j : Fin 7) :
    compactRiskChunkW50 T K NarrowObsCacheN7W40.table j = some (chunk j) := by
  fin_cases j
  · exact checked00
  · exact checked01
  · exact checked02
  · exact checked03
  · exact checked04
  · exact checked05
  · exact checked06

theorem checkedRow :
    compactRiskRowW50 (shiftAffineDataW41 A B (compactRiskTimeBoxW50 p)) K
      NarrowObsCacheN7W40.table p = some (row p) := by
  rw [checked_T, compactRiskRow_from_chunks_w50 _ _ _ _ _ chunks]
  decide +kernel

theorem checked : ∃ K, compactRiskCoeffW50 B W p = some K ∧
      compactRiskRowW50 (shiftAffineDataW41 A B (compactRiskTimeBoxW50 p)) K
        NarrowObsCacheN7W40.table p = some (row p) := ⟨K,checked_K,checkedRow⟩
#print axioms checked
end MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P253


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P254
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨12,by decide⟩,⟨7,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨241077702429156805647836087484139419978,241077702429156805647836087484139419979⟩,⟨650909796558723375249157436207176433940,650909796558723375249157436207176433944⟩,⟨533022800070865697287365589427432257571,533263877773294854093013425514916396994⟩,⟨482155404858313611295672174968278839956,482155404858313611295672174968278839958⟩⟩
def K : DyadicBox := ⟨1263412975798214576663229570176016472787,1265424500845204914165088839724287916023⟩
def obs : Array DyadicBox := #[⟨4681677475729328571490703020402399897,4699058428093243811865225840514334393⟩,⟨6150866101647027355874990955021658478,6163765437485503665724420914169810138⟩,⟨3123810918851618265849985524274250833,3127359777959842743162435412196572556⟩,⟨215851659022811687763546931131461716,216030526202009872048010553182211358⟩,⟨368147878419038458370845847540320273,368575706267378976207598619056344721⟩,⟨65100628694794205677224635820216031,65239364660046702827609199254785182⟩,⟨3919026529448806484534752244973973,3933150073678223953503292830953714⟩]
def chunk (j : Fin 7) : DyadicBox := obs[j.val]?.getD (integer 0)
theorem checked_T : shiftAffineDataW41 A B (compactRiskTimeBoxW50 p) = T := by decide +kernel
theorem checked_K : compactRiskCoeffW50 B W p = some K := by decide +kernel
theorem checked00 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 0 = some (chunk 0) := by decide +kernel
theorem checked01 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 1 = some (chunk 1) := by decide +kernel
theorem checked02 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 2 = some (chunk 2) := by decide +kernel
theorem checked03 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 3 = some (chunk 3) := by decide +kernel
theorem checked04 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 4 = some (chunk 4) := by decide +kernel
theorem checked05 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 5 = some (chunk 5) := by decide +kernel
theorem checked06 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 6 = some (chunk 6) := by decide +kernel
theorem chunks (j : Fin 7) :
    compactRiskChunkW50 T K NarrowObsCacheN7W40.table j = some (chunk j) := by
  fin_cases j
  · exact checked00
  · exact checked01
  · exact checked02
  · exact checked03
  · exact checked04
  · exact checked05
  · exact checked06

theorem checkedRow :
    compactRiskRowW50 (shiftAffineDataW41 A B (compactRiskTimeBoxW50 p)) K
      NarrowObsCacheN7W40.table p = some (row p) := by
  rw [checked_T, compactRiskRow_from_chunks_w50 _ _ _ _ _ chunks]
  decide +kernel

theorem checked : ∃ K, compactRiskCoeffW50 B W p = some K ∧
      compactRiskRowW50 (shiftAffineDataW41 A B (compactRiskTimeBoxW50 p)) K
        NarrowObsCacheN7W40.table p = some (row p) := ⟨K,checked_K,checkedRow⟩
#print axioms checked
end MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P254


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P255
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨12,by decide⟩,⟨7,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨259337543042811522974773629327284420398,259337543042811522974773629327284420399⟩,⟨700211366215591112031888799183667935074,700211366215591112031888799183667935078⟩,⟨573395307667656277297224494442625853499,573654645210699088820199268071953137923⟩,⟨518675086085623045949547258654568840796,518675086085623045949547258654568840798⟩⟩
def K : DyadicBox := ⟨1532194053620682614007075870626833875626,1534901356317199399161093635435103929145⟩
def obs : Array DyadicBox := #[⟨3555222015002643363863343104399688205,3571051067411697994613112626186191392⟩,⟨5869605962858640615304116314969332825,5884381493272044953401547636728503688⟩,⟨4335183796088954769631015242113556954,4340734643687976300427429199518293492⟩,⟨386006883327552933246988899909125818,386298356494439578915069202788521155⟩,⟨360587100986477007350466622589470498,360945099256000122601349770841578496⟩,⟨86912981715176813351846445594048855,87077152314048809663427249164827771⟩,⟨5630846543127292111725764694612357,5650396276765339070622979838631374⟩]
def chunk (j : Fin 7) : DyadicBox := obs[j.val]?.getD (integer 0)
theorem checked_T : shiftAffineDataW41 A B (compactRiskTimeBoxW50 p) = T := by decide +kernel
theorem checked_K : compactRiskCoeffW50 B W p = some K := by decide +kernel
theorem checked00 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 0 = some (chunk 0) := by decide +kernel
theorem checked01 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 1 = some (chunk 1) := by decide +kernel
theorem checked02 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 2 = some (chunk 2) := by decide +kernel
theorem checked03 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 3 = some (chunk 3) := by decide +kernel
theorem checked04 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 4 = some (chunk 4) := by decide +kernel
theorem checked05 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 5 = some (chunk 5) := by decide +kernel
theorem checked06 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 6 = some (chunk 6) := by decide +kernel
theorem chunks (j : Fin 7) :
    compactRiskChunkW50 T K NarrowObsCacheN7W40.table j = some (chunk j) := by
  fin_cases j
  · exact checked00
  · exact checked01
  · exact checked02
  · exact checked03
  · exact checked04
  · exact checked05
  · exact checked06

theorem checkedRow :
    compactRiskRowW50 (shiftAffineDataW41 A B (compactRiskTimeBoxW50 p)) K
      NarrowObsCacheN7W40.table p = some (row p) := by
  rw [checked_T, compactRiskRow_from_chunks_w50 _ _ _ _ _ chunks]
  decide +kernel

theorem checked : ∃ K, compactRiskCoeffW50 B W p = some K ∧
      compactRiskRowW50 (shiftAffineDataW41 A B (compactRiskTimeBoxW50 p)) K
        NarrowObsCacheN7W40.table p = some (row p) := ⟨K,checked_K,checkedRow⟩
#print axioms checked
end MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P255
