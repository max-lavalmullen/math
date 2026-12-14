import MathProofs.SequentialMiddleCurvatureReplayW48
import MathProofs.SequentialMiddleObsCacheN5W40Certified



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2070B2165W48.P216
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2070 1000).hull (ratio 2165 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨10,by decide⟩,⟨8,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨309904866194556384671142062340507058284,309904866194556384671142062340507058285⟩,⟨641503073022731716269264069044849610647,670944035311214572813022564967197781188⟩,⟨685199659156164166507895099834861105865,685509564022358722892566241897201612927⟩,⟨568322747918766970624610278443133012612,568579791224021953424530952472279612809⟩⟩
def K : DyadicBox := ⟨5626418867884379349313910256438883624094,5639459953465467245599023489014478571235⟩
def mask : ℕ := 1267650600228229313534430806015
def R : DyadicBox := ⟨-52711506397941508856009999801300882,-47568108877090766299131171626578436⟩
def obs : Array DyadicBox := #[⟨-6589719573824549125540672291786825752,-5738550479614074049896591553315647362⟩,⟨-13565794539119665804804694484035210605,-12387647348943850485665649856667710218⟩,⟨-5512939346158667022245810105485588011,-5048564214200178082156319179645426787⟩,⟨-2432379998237737404409134703231927663,-2188743698152818801245632617422586205⟩,⟨-461045926120438539206609740185523644,-411409094379521449308319687656974682⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2070B2165W48.P216



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2070B2165W48.P217
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2070 1000).hull (ratio 2165 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨10,by decide⟩,⟨8,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨339725107018144318304391279120141345403,339725107018144318304391279120141345404⟩,⟨703230971527558738890089947778692584983,735504856694282449129007119295106012801⟩,⟨751132211617117087771009118134632514685,751471936724135232089313509413752656034⟩,⟨748674058238224063872254192293205632251,749012671561714893390061634261678362084⟩⟩
def K : DyadicBox := ⟨8468896126480697243982643195372004223211,8491666809145400161375638783368905550213⟩
def mask : ℕ := 1267650600228229390501251383295
def R : DyadicBox := ⟨-67502083129034338500135294243685602,-58948709483155293214584211201775386⟩
def obs : Array DyadicBox := #[⟨-8583496818417504994603740812932197357,-7191132702619426275402366620873609847⟩,⟨-19326686238167880885295181914533906826,-17049766358208648425788631623801098381⟩,⟨-5799055276989613027243069109521848142,-5211811947929049566428910544394841888⟩,⟨-2261247779877498947785388579382642461,-1951516619712181673589455424660127693⟩,⟨-605709260450383892370621079552493103,-537297953397196560551264321641412874⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2070B2165W48.P217



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2070B2165W48.P218
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2070 1000).hull (ratio 2165 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨10,by decide⟩,⟨9,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨309453888861460346983409001747016456453,309453888861460346983409001747016456454⟩,⟨640569549943222918255656633616324064856,669967669385061651219080488782290628224⟩,⟨684202548272688827180317302862653385217,684512002161550287527300711864400401677⟩,⟨565845266141313116651878253799690083717,566101188921114705578450790323344398557⟩⟩
def K : DyadicBox := ⟨5593342488824260793366174233986966346856,5606277001418545038299960764104337040946⟩
def mask : ℕ := 1267650600228229313534430806015
def R : DyadicBox := ⟨-22781936338355792691927523284982429,-20567625911781043851829475702138019⟩
def obs : Array DyadicBox := #[⟨-6558612935571047783107603811919530506,-5713951207928351244800828800545585713⟩,⟨-13495029037976535324848860371248369157,-12328505230568009741762037471194097985⟩,⟨-5511139033865860648309313289485979689,-5047757480089203630465671156799381987⟩,⟨-2431617345901482097799840524368339651,-2189515364288747956658197914560025259⟩,⟨-458376047778777879790814456447599824,-409358185098876381732257410337781939⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2070B2165W48.P218



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2070B2165W48.P219
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2070 1000).hull (ratio 2165 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨10,by decide⟩,⟨9,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨340176084351240355992124339713631947235,340176084351240355992124339713631947236⟩,⟨704164494607067536903697383207218130775,736481222620435370722949195480013165767⟩,⟨752129322500592427098586915106840235336,752469498584943667454579039446553867287⟩,⟨751659561142969114899386988038195204484,751999524761758336570530989389637174286⟩⟩
def K : DyadicBox := ⟨8523888460912999635916050142993661897265,8546857054928519181494179861985041108904⟩
def mask : ℕ := 1267650600228229390501251383295
def R : DyadicBox := ⟨-29393421192922951550510230275999506,-25654906875560223437534756148121030⟩
def obs : Array DyadicBox := #[⟨-8611374569140800135668160979555552580,-7209138928266963601104538563151491671⟩,⟨-19429904119226013354089788577924082901,-17133249648151416904702234425929586534⟩,⟨-5807932628184051492226578062610980334,-5216708075883018132838594496500064077⟩,⟨-2255636592767067387324333884633044908,-1945597764746800966129043388361853853⟩,⟨-607710518510253473408945505074699718,-538437324835135424934349435037177439⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2070B2165W48.P219
