import MathProofs.SequentialMiddleCurvatureReplayW48
import MathProofs.SequentialMiddleObsCacheN5W40Certified



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P144
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1890 1000).hull (ratio 1974 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨7,by decide⟩,⟨2,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨226230450518783080546990809990463112861,226230450518783080546990809990463112862⟩,⟨427575551480500022233812630881975283306,446578909324077800999759858921174184791⟩,⟨500195526097029391089396680888913942535,500421756547548174169943671698904405651⟩,⟨221086911960997121927942423628556151810,221186906041486039667394229338021803628⟩⟩
def K : DyadicBox := ⟨2182572629049308379381349929404633719159,2185757921233556397986319964724757174327⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-85153714537652956414439354834336618,-81294433463059296398186635272904396⟩
def obs : Array DyadicBox := #[⟨-1982274168142644379697950193618326876,-1789776340792085565323340280448314727⟩,⟨-5682499971716469196753557996784378665,-5462753259609110762564099188552523528⟩,⟨-4219699675063865012784550916725187580,-4077940437176401755445205729246641862⟩,⟨-1196585928734362843565943544055781026,-1157441216933591129970339403063668329⟩,⟨-102846056541917140266958409077688733,-98482171504598192583017171732780849⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P144



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P145
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1890 1000).hull (ratio 1974 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨7,by decide⟩,⟨2,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨237790958918860278721247291052857175487,237790958918860278721247291052857175488⟩,⟨449424912356645926783157380089900061669,469399352905830190195742152538340064414⟩,⟨525755810169600076252677760517867215001,525993601128518936531399007808920072180⟩,⟨256741377667962225850082070543645091750,256857497694044524459693143393280390309⟩⟩
def K : DyadicBox := ⟨2444254170787760808296471961924267676083,2448072165015292122237607506683180063645⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-97110426659051454858122291223716043,-92580364775847504701133778802238778⟩
def obs : Array DyadicBox := #[⟨-2386497607570468407129468127241893865,-2156266401659024435380907222866756845⟩,⟨-6363952773058623113046949417325393141,-6136557375069584059532276818654338770⟩,⟨-4721076920357659352598812495657120638,-4534315594221382999832539968302950489⟩,⟨-1435484322867861535132663143590847968,-1384178801809407429143322796302869181⟩,⟨-128089595646237109867256397625436643,-122417176074403695237994563582875308⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P145



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P146
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1890 1000).hull (ratio 1974 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨7,by decide⟩,⟨3,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨224108930509474809980638396736296042924,224108930509474809980638396736296042925⟩,⟨423565878662907390863406569831599521125,442391028825703274901780195157448388735⟩,⟨495504845356448804867191495183950550904,495728954286958279677172133580686846951⟩,⟨214925201115094245138878150049971331482,215022408352143134440162129312770956697⟩⟩
def K : DyadicBox := ⟨2138996126611257028780292040718310520661,2142078735140694887318612056795017660532⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-76929748739419564265223643337404950,-73453558675644062258849611762168861⟩
def obs : Array DyadicBox := #[⟨-1915642172519813043599501921556452076,-1729554635939582512261434822354257165⟩,⟨-5558048721452849659907112745924511686,-5341221426208002736276014628620899344⟩,⟨-4122996257171058561316602566845479978,-3988838264448537689995028281180516649⟩,⟨-1156509947430241075237020988347586192,-1116996829782512493233110947388363492⟩,⟨-98742842474250050236089851542630306,-94593936897755337172098155141418741⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P146



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P147
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1890 1000).hull (ratio 1974 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨7,by decide⟩,⟨3,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨239912478928168549287599704307024245424,239912478928168549287599704307024245425⟩,⟨453434585174238558153563441140275823850,473587233404204716293721816302065860470⟩,⟨530446490910180662474882946222830606632,530686403389108831024170545927137630881⟩,⟨263674643258497666095143758314528231159,263793899089912635641093619806303232628⟩⟩
def K : DyadicBox := ⟨2497107725534721532709099115767888852029,2501056688266441805221317503575870507331⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-92070268513311598096087335954564357,-87754133713629009821383283510607059⟩
def obs : Array DyadicBox := #[⟨-2468860052222480579993626360586022686,-2231134516062042137243072012905872069⟩,⟨-6490046017820187352445172761375329646,-6263004412541479724821545591808672881⟩,⟨-4807025558459296429729836136915931692,-4611488798768091657987219178283935252⟩,⟨-1482100282241001566691465894264814515,-1427284516288368134263771431375422305⟩,⟨-133294308030159585127172424368367351,-127357347060424854012525154193058630⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P147
