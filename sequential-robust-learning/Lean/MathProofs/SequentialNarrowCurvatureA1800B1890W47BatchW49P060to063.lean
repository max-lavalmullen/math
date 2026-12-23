import MathProofs.SequentialNarrowCurvatureReplayW47
import MathProofs.SequentialNarrowObsCacheN5W40Certified



open Set
namespace MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P060
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1800 1000).hull (ratio 1890 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : NarrowCurvTimeW47 := (⟨3,by decide⟩,⟨0,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨130885330150168752937334502832329295760,130885330150168752937334502832329295761⟩,⟨235593594270303755287202105098192732367,247373273983818943051562210353102368989⟩,⟨289387464962023112744446585762280072925,289518350292173281497383920265112402224⟩,⟨42813700932244122785505938928794207352,42833064885628222343527425106509627623⟩⟩
def K : DyadicBox := ⟨1063704018532532235281604838781402998758,1064563896505397361287521062611235304305⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-17049635891668615664391529333903421,-16578002362900401518029622439574586⟩
def obs : Array DyadicBox := #[⟨-281326887520922034132089092830892257,-260950848667563009589664257138131643⟩,⟨-946593547614590372506979252965831400,-920393128491953163659170664295521683⟩,⟨-625941610423370846931968416712987736,-619001626835844079229109314320206775⟩,⟨-142342334325486217677810523185580539,-140524873906219331518469098718643705⟩,⟨-12873466536127059980623228612754145,-12631491104410578341802890093200927⟩]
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
end MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P060



open Set
namespace MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P061
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1800 1000).hull (ratio 1890 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : NarrowCurvTimeW47 := (⟨3,by decide⟩,⟨0,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨133778733010561163089734636281268202038,133778733010561163089734636281268202039⟩,⟨240801719419010093561522345306282763668,252841805389960598239598462571596901854⟩,⟨295784778686350731591403280817883994705,295918557419361292754493015454165262911⟩,⟨45716301494338248028431812482846692213,45736978247614746557616991954797323920⟩⟩
def K : DyadicBox := ⟨1081038392791479683052385669003773773589,1081928107208807850605528198854181821967⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-18626676104558777850572191649937810,-18102054691418653446297685268206580⟩
def obs : Array DyadicBox := #[⟨-307301269318245806855572201477592121,-284615496173781298890034499604346404⟩,⟨-1034604692697694650748052855498539590,-1005389596417854942903227193868835661⟩,⟨-684111629385702096453518317940198270,-676476684359762824333354953965033130⟩,⟨-155004930465668978530386950977886299,-152992220896945160324642119978546138⟩,⟨-13889003041306860336161718917456606,-13617716620059233842823548691091389⟩]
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
end MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P061



open Set
namespace MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P062
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1800 1000).hull (ratio 1890 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : NarrowCurvTimeW47 := (⟨3,by decide⟩,⟨1,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨128025836659388316899614037519887654542,128025836659388316899614037519887654543⟩,⟨230446505986898970419305267535797778175,241968831286243918940270530912587667087⟩,⟨283065124853907568665046636956471604192,283193150690566956981946250993991491850⟩,⟨40068466422606923077967977841487817408,40086588750251702328568596556024899194⟩⟩
def K : DyadicBox := ⟨1047209482785814454415705894345658191364,1048041207534056972445732433693732016309⟩
def mask : ℕ := 1267650600228229400397191577599
def R : DyadicBox := ⟨-15233090367728907159839472013952893,-14781854491447344661579392993431100⟩
def obs : Array DyadicBox := #[⟨-257011123404489429725857925346334212,-238747194504497778229439233635816203⟩,⟨-864418712121874793933513690021642438,-840953828299359797190887706566917253⟩,⟨-574179671810599753260203533065207539,-563314369447097764050054059164663289⟩,⟨-130573632904007986361643453851710063,-128934908607575517987375259600905457⟩,⟨-11921955747553556501108114268512475,-11706292320407150723222312206761828⟩]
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
end MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P062



open Set
namespace MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P063
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1800 1000).hull (ratio 1890 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : NarrowCurvTimeW47 := (⟨3,by decide⟩,⟨1,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨136638226501341599127455101593709843256,136638226501341599127455101593709843257⟩,⟨245948807702414878429419182868677717860,258246248087535622350890142012111603756⟩,⟨302107118794466275670803229623692463438,302243757020967617269930684725286173285⟩,⟨48710939045020196828981473331654198778,48732970225049604425919049755594340890⟩⟩
def K : DyadicBox := ⟨1098828640812331651573207487160851868097,1099749238258592194070934390793752581555⟩
def mask : ℕ := 1267650600228229399297679949823
def R : DyadicBox := ⟨-19824643653909992821105703737520737,-19207048202651154371335879285877243⟩
def obs : Array DyadicBox := #[⟨-334324661980200007126479298377888396,-309179652413605439247437386815937540⟩,⟨-1126413294778161656748071742122823635,-1093961460813945543394788141231821102⟩,⟨-748165663990488701380740050634931168,-733763795775446390165088568456520818⟩,⟨-168295497127450733707809030907142001,-166075006968563672303751998950991401⟩,⟨-14947035448287012818817879131161808,-14643910050149580574488368262216513⟩]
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
end MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P063
