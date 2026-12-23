import MathProofs.SequentialLongHighStateW44Literals


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P092
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨4,by decide⟩,⟨6,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨55540091859865022477599019128802331283,55540091859865022477599019128802331284⟩,⟨305470505229257623626794605208412822056,305470505229257623626794605208412822062⟩,⟨122799143102161564697971431293781954466,122854683194021429720449030312910756801⟩,⟨111080183719730044955198038257604662566,111080183719730044955198038257604662568⟩⟩
def K : DyadicBox := ⟨395575962190700854554007587067861857793,395599267985999952310346859390107379690⟩
def obs : Array DyadicBox := #[⟨9130170544536619677604742737891107460,9131637997729021072727989507262002963⟩,⟨6633101216019476278990890741067135742,6634033312794119483402500297114899614⟩,⟨3485790133111548424609824722646304852,3486456745816143974468079813478896997⟩,⟨1315614126429885860614660227341386024,1315935877210441136890730348384288258⟩,⟨353749245230014522966645209038321528,353848844008774051998087582094410498⟩,⟨67265618045794471652043388461761664,67286031613118776536351604569689820⟩,⟨8992070346848361867295021370840097,8994881190552027049393845558930044⟩,⟨841491589315608833540965953822228,841753604034093513501943118289293⟩,⟨54972942604564574697851385090057,54989553066865003045652657680155⟩,⟨2502853299168724049560420565150,2503571760704414456154828861660⟩]
def chunk (j : Fin 10) : DyadicBox := obs[j.val]?.getD (integer 0)
theorem checked_T : shiftAffineDataW41 A B (highTimeBoxW44 p) = T := by decide +kernel
theorem checked_K : longHighCoeffW44 B W p = some K := by decide +kernel

theorem checked00 :
    longHighChunkW44 T K ObsCacheN10W40.table 0 = some (chunk 0) := by decide +kernel

theorem checked01 :
    longHighChunkW44 T K ObsCacheN10W40.table 1 = some (chunk 1) := by decide +kernel

theorem checked02 :
    longHighChunkW44 T K ObsCacheN10W40.table 2 = some (chunk 2) := by decide +kernel

theorem checked03 :
    longHighChunkW44 T K ObsCacheN10W40.table 3 = some (chunk 3) := by decide +kernel

theorem checked04 :
    longHighChunkW44 T K ObsCacheN10W40.table 4 = some (chunk 4) := by decide +kernel

theorem checked05 :
    longHighChunkW44 T K ObsCacheN10W40.table 5 = some (chunk 5) := by decide +kernel

theorem checked06 :
    longHighChunkW44 T K ObsCacheN10W40.table 6 = some (chunk 6) := by decide +kernel

theorem checked07 :
    longHighChunkW44 T K ObsCacheN10W40.table 7 = some (chunk 7) := by decide +kernel

theorem checked08 :
    longHighChunkW44 T K ObsCacheN10W40.table 8 = some (chunk 8) := by decide +kernel

theorem checked09 :
    longHighChunkW44 T K ObsCacheN10W40.table 9 = some (chunk 9) := by decide +kernel

theorem allChunks (j : Fin 10) :
    longHighChunkW44 T K ObsCacheN10W40.table j = some (chunk j) := by
  fin_cases j
  · exact checked00
  · exact checked01
  · exact checked02
  · exact checked03
  · exact checked04
  · exact checked05
  · exact checked06
  · exact checked07
  · exact checked08
  · exact checked09

theorem cert :
    ∃ K, longHighCoeffW44 B W p = some K ∧
      longHighRowW44 (shiftAffineDataW41 A B (highTimeBoxW44 p)) K ObsCacheN10W40.table p = some (row p) := by
  refine ⟨K,checked_K,?_⟩
  rw [checked_T,longHighRow_from_chunks_w44 _ _ _ _ _ allChunks]
  decide +kernel

#print axioms cert
end MathProofs.SequentialRobustLearning.LongHighStateW44.P092


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P093
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨4,by decide⟩,⟨6,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨66961560231672824369215839546634224840,66961560231672824369215839546634224841⟩,⟨368288581274200534030687117506488236620,368288581274200534030687117506488236626⟩,⟨148052009672228614680336221237608271121,148118971232460287504705437077154905349⟩,⟨133923120463345648738431679093268449680,133923120463345648738431679093268449682⟩⟩
def K : DyadicBox := ⟨407433418742410690336130825932244590015,407468311430359297618444600950889397187⟩
def obs : Array DyadicBox := #[⟨9479112949592467464694737379147981423,9481472154081118543809029477248918504⟩,⟨7020092972293929212885417499947453863,7021437526686034148759291351747082870⟩,⟨3811521317862340761837530177165095978,3812291007772674458926963782880607844⟩,⟨1494224448545494207363022556914925692,1494605460158734065824886066414359570⟩,⟨416713690470806601932021213806647319,416834446138458200075654150054897638⟩,⟨81729210555584295578593030229416180,81754389495514507706432505716248214⟩,⟨11188390786442117750806701225290867,11191884845168849796763393900247009⟩,⟨1064531429439519848380473385318221,1064856162281571360670100251093042⟩,⟨70258289229702275024450492074262,70278596622530467272855474027753⟩,⟨3214933669679473463359756116497,3215791814883791057480794276260⟩]
def chunk (j : Fin 10) : DyadicBox := obs[j.val]?.getD (integer 0)
theorem checked_T : shiftAffineDataW41 A B (highTimeBoxW44 p) = T := by decide +kernel
theorem checked_K : longHighCoeffW44 B W p = some K := by decide +kernel

theorem checked00 :
    longHighChunkW44 T K ObsCacheN10W40.table 0 = some (chunk 0) := by decide +kernel

theorem checked01 :
    longHighChunkW44 T K ObsCacheN10W40.table 1 = some (chunk 1) := by decide +kernel

theorem checked02 :
    longHighChunkW44 T K ObsCacheN10W40.table 2 = some (chunk 2) := by decide +kernel

theorem checked03 :
    longHighChunkW44 T K ObsCacheN10W40.table 3 = some (chunk 3) := by decide +kernel

theorem checked04 :
    longHighChunkW44 T K ObsCacheN10W40.table 4 = some (chunk 4) := by decide +kernel

theorem checked05 :
    longHighChunkW44 T K ObsCacheN10W40.table 5 = some (chunk 5) := by decide +kernel

theorem checked06 :
    longHighChunkW44 T K ObsCacheN10W40.table 6 = some (chunk 6) := by decide +kernel

theorem checked07 :
    longHighChunkW44 T K ObsCacheN10W40.table 7 = some (chunk 7) := by decide +kernel

theorem checked08 :
    longHighChunkW44 T K ObsCacheN10W40.table 8 = some (chunk 8) := by decide +kernel

theorem checked09 :
    longHighChunkW44 T K ObsCacheN10W40.table 9 = some (chunk 9) := by decide +kernel

theorem allChunks (j : Fin 10) :
    longHighChunkW44 T K ObsCacheN10W40.table j = some (chunk j) := by
  fin_cases j
  · exact checked00
  · exact checked01
  · exact checked02
  · exact checked03
  · exact checked04
  · exact checked05
  · exact checked06
  · exact checked07
  · exact checked08
  · exact checked09

theorem cert :
    ∃ K, longHighCoeffW44 B W p = some K ∧
      longHighRowW44 (shiftAffineDataW41 A B (highTimeBoxW44 p)) K ObsCacheN10W40.table p = some (row p) := by
  refine ⟨K,checked_K,?_⟩
  rw [checked_T,longHighRow_from_chunks_w44 _ _ _ _ _ allChunks]
  decide +kernel

#print axioms cert
end MathProofs.SequentialRobustLearning.LongHighStateW44.P093


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P094
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨4,by decide⟩,⟨7,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨55042480237126319532248665111048977919,55042480237126319532248665111048977920⟩,⟨302733641304194757427367658110769378554,302733641304194757427367658110769378560⟩,⟨121698923804286292485801798560529290178,121753966284523418805334047225640339160⟩,⟨110084960474252639064497330222097955838,110084960474252639064497330222097955840⟩⟩
def K : DyadicBox := ⟨395116739342406253196042771081019884697,395139602806837831975353013260143994010⟩
def obs : Array DyadicBox := #[⟨9101157439196344828597477018369814658,9102590420914350397061661243867271331⟩,⟨6607467786179042438198353755608178085,6608384257573456717402132905186098315⟩,⟨3468126877423094210644374393123553878,3468787133091271146415123013463252646⟩,⟨1307024646464461257019388984679901543,1307343164201404305290404772684488459⟩,⟨350917161602842907638972413983138985,351015713194436920478938165341971490⟩,⟨66638307726384763354692954841154775,66658500598616513761773421458740668⟩,⟨8898572056668418946463503278121802,8901352424242151845183911763257485⟩,⟨832071056690251325262998147078547,832330308052905921913732840249970⟩,⟨54328051878544685457848420615180,54344497880460572669181604991960⟩,⟨2472717310949038826756598980584,2473429367197249227793360115152⟩]
def chunk (j : Fin 10) : DyadicBox := obs[j.val]?.getD (integer 0)
theorem checked_T : shiftAffineDataW41 A B (highTimeBoxW44 p) = T := by decide +kernel
theorem checked_K : longHighCoeffW44 B W p = some K := by decide +kernel

theorem checked00 :
    longHighChunkW44 T K ObsCacheN10W40.table 0 = some (chunk 0) := by decide +kernel

theorem checked01 :
    longHighChunkW44 T K ObsCacheN10W40.table 1 = some (chunk 1) := by decide +kernel

theorem checked02 :
    longHighChunkW44 T K ObsCacheN10W40.table 2 = some (chunk 2) := by decide +kernel

theorem checked03 :
    longHighChunkW44 T K ObsCacheN10W40.table 3 = some (chunk 3) := by decide +kernel

theorem checked04 :
    longHighChunkW44 T K ObsCacheN10W40.table 4 = some (chunk 4) := by decide +kernel

theorem checked05 :
    longHighChunkW44 T K ObsCacheN10W40.table 5 = some (chunk 5) := by decide +kernel

theorem checked06 :
    longHighChunkW44 T K ObsCacheN10W40.table 6 = some (chunk 6) := by decide +kernel

theorem checked07 :
    longHighChunkW44 T K ObsCacheN10W40.table 7 = some (chunk 7) := by decide +kernel

theorem checked08 :
    longHighChunkW44 T K ObsCacheN10W40.table 8 = some (chunk 8) := by decide +kernel

theorem checked09 :
    longHighChunkW44 T K ObsCacheN10W40.table 9 = some (chunk 9) := by decide +kernel

theorem allChunks (j : Fin 10) :
    longHighChunkW44 T K ObsCacheN10W40.table j = some (chunk j) := by
  fin_cases j
  · exact checked00
  · exact checked01
  · exact checked02
  · exact checked03
  · exact checked04
  · exact checked05
  · exact checked06
  · exact checked07
  · exact checked08
  · exact checked09

theorem cert :
    ∃ K, longHighCoeffW44 B W p = some K ∧
      longHighRowW44 (shiftAffineDataW41 A B (highTimeBoxW44 p)) K ObsCacheN10W40.table p = some (row p) := by
  refine ⟨K,checked_K,?_⟩
  rw [checked_T,longHighRow_from_chunks_w44 _ _ _ _ _ allChunks]
  decide +kernel

#print axioms cert
end MathProofs.SequentialRobustLearning.LongHighStateW44.P094


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P095
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨4,by decide⟩,⟨7,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨67459171854411527314566193564387578204,67459171854411527314566193564387578205⟩,⟨371025445199263400230114064604131680122,371025445199263400230114064604131680128⟩,⟨149152228970103886892505853970860935409,149219688141958298419820420164425322990⟩,⟨134918343708823054629132387128775156408,134918343708823054629132387128775156410⟩⟩
def K : DyadicBox := ⟨408009108709726789653968254436374905569,408044571981200409124248386452342706810⟩
def obs : Array DyadicBox := #[⟨9480856158674816570209210645883189660,9483257968242658885884299566836251404⟩,⟨7028372368949095325928637061646241638,7029737300157732622536066166119552531⟩,⟨3822284586984488638310427391211546133,3823056558365100281879687602064639599⟩,⟨1501188797863378991320028197032741943,1501571644234325480326686422563810423⟩,⟨419358552571253600196669471444105730,419480094806333199160882704632826639⟩,⟨82359214919414747582913555910655076,82384589378417371107597301938440966⟩,⟨11285741931540512974002970334571768,11289265398479398678788728170909815⟩,⟨1074486692284050309501397669716046,1074814164115044454526288882743705⟩,⟨70941021740150202065971395476983,70961488887305752717837595266353⟩,⟨3246641401461307531024091405957,3247505386244146269514200783374⟩]
def chunk (j : Fin 10) : DyadicBox := obs[j.val]?.getD (integer 0)
theorem checked_T : shiftAffineDataW41 A B (highTimeBoxW44 p) = T := by decide +kernel
theorem checked_K : longHighCoeffW44 B W p = some K := by decide +kernel

theorem checked00 :
    longHighChunkW44 T K ObsCacheN10W40.table 0 = some (chunk 0) := by decide +kernel

theorem checked01 :
    longHighChunkW44 T K ObsCacheN10W40.table 1 = some (chunk 1) := by decide +kernel

theorem checked02 :
    longHighChunkW44 T K ObsCacheN10W40.table 2 = some (chunk 2) := by decide +kernel

theorem checked03 :
    longHighChunkW44 T K ObsCacheN10W40.table 3 = some (chunk 3) := by decide +kernel

theorem checked04 :
    longHighChunkW44 T K ObsCacheN10W40.table 4 = some (chunk 4) := by decide +kernel

theorem checked05 :
    longHighChunkW44 T K ObsCacheN10W40.table 5 = some (chunk 5) := by decide +kernel

theorem checked06 :
    longHighChunkW44 T K ObsCacheN10W40.table 6 = some (chunk 6) := by decide +kernel

theorem checked07 :
    longHighChunkW44 T K ObsCacheN10W40.table 7 = some (chunk 7) := by decide +kernel

theorem checked08 :
    longHighChunkW44 T K ObsCacheN10W40.table 8 = some (chunk 8) := by decide +kernel

theorem checked09 :
    longHighChunkW44 T K ObsCacheN10W40.table 9 = some (chunk 9) := by decide +kernel

theorem allChunks (j : Fin 10) :
    longHighChunkW44 T K ObsCacheN10W40.table j = some (chunk j) := by
  fin_cases j
  · exact checked00
  · exact checked01
  · exact checked02
  · exact checked03
  · exact checked04
  · exact checked05
  · exact checked06
  · exact checked07
  · exact checked08
  · exact checked09

theorem cert :
    ∃ K, longHighCoeffW44 B W p = some K ∧
      longHighRowW44 (shiftAffineDataW41 A B (highTimeBoxW44 p)) K ObsCacheN10W40.table p = some (row p) := by
  refine ⟨K,checked_K,?_⟩
  rw [checked_T,longHighRow_from_chunks_w44 _ _ _ _ _ allChunks]
  decide +kernel

#print axioms cert
end MathProofs.SequentialRobustLearning.LongHighStateW44.P095
