import MathProofs.SequentialLongHighStateW44Literals


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P336
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨16,by decide⟩,⟨8,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨218025909186630040486512413213447476394,218025909186630040486512413213447476395⟩,⟨1199142500526465222675818272673961120167,1199142500526465222675818272673961120173⟩,⟨482055285211639019515678945614932370306,482273311120825649556165458028145817786⟩,⟨436051818373260080973024826426894952788,436051818373260080973024826426894952790⟩⟩
def K : DyadicBox := ⟨1010956792466488692250912293099285732403,1011875027836090850825243641942165960046⟩
def obs : Array DyadicBox := #[⟨108677807152901535371282952045343513,109293310368669394896476218227691784⟩,⟨287651880780463364278602694392227812,288938666760081341516026082157952490⟩,⟨547007162179388687546123648843048477,548792734628049087661098061533136391⟩,⟨584409895166120305756254459531064029,585608438662593846299991808549837151⟩,⟨330618140362573721276307904768633827,330952875676859593105163185715550460⟩,⟨102273997859608168721471088365661142,102302644540770606573061526782713707⟩,⟨19178670913963576946594457695308413,19182560129163699855620616013142478⟩,⟨2386791236518048947913137982365026,2387987768802978004630199733349115⟩,⟨199103771389322735487444259907887,199220970029600263129570436624712⟩,⟨10719701015253372362165709261071,10724856591081615872029758438312⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P336


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P337
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨16,by decide⟩,⟨8,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨231146815149008731285142068596486562727,231146815149008731285142068596486562728⟩,⟨1271307483319548022068281377280676094998,1271307483319548022068281377280676095004⟩,⟨511065608294458304871449113666831790189,511296755109607313602734255735428276755⟩,⟨462293630298017462570284137192973125454,462293630298017462570284137192973125456⟩⟩
def K : DyadicBox := ⟨1144885329136055804421009661637695287084,1146054202533340018051539264834980588429⟩
def obs : Array DyadicBox := #[⟨46782744361930503656797483995910794,47086825218986926608133407693634453⟩,⟨144912414603315067225487934063664913,145681566741559099754307371570925636⟩,⟨324908315152859763259476580097950746,326227136347077909065900370845230488⟩,⟨412184251076049777206637123252971392,413302669364713301326333328910403815⟩,⟨269990678674735145588167442585913712,270386795999390107446640287592307842⟩,⟨91124679503898934162669041595184957,91173969596430321058335756639554822⟩,⟨17574989969239383354746327469660433,17576874698825125332653552666579731⟩,⟨2206294125799352146714006892051130,2207280098812224355122023590235945⟩,⟨189431194776647274626837728068652,189551323282689885301298453739205⟩,⟨10663384367002561208194706670304,10669451634518848368023520915648⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P337


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P338
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨16,by decide⟩,⟨9,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨217827479160067783903909866552311611588,217827479160067783903909866552311611589⟩,⟨1198051135380372811471504266037713863734,1198051135380372811471504266037713863740⟩,⟨481616556422909870211544714947160973220,481834383902069937995448624813713284836⟩,⟨435654958320135567807819733104623223176,435654958320135567807819733104623223178⟩⟩
def K : DyadicBox := ⟨1009112827618919840304200900457711416963,1010027719786625693801292346357188784570⟩
def obs : Array DyadicBox := #[⟨110010225470534781055950148934684855,110631912314798944648898209226865185⟩,⟨290468270144945728286516888648043356,291764105482311164744052848446313274⟩,⟨550980976203876702082318469968303193,552773256025653727523717343947997088⟩,⟨587188609492175026818923811697333632,588387489426533314996309128325912009⟩,⟨331525588432840781184773813077944655,331859233272880268563124923080110174⟩,⟨102441350852280680796632369335256910,102469723361087822805721710883701879⟩,⟨19203297389048136661317817968733683,19207228126140295702183316618474500⟩,⟨2389346812081385948427746851980595,2390545760254792401311638503348821⟩,⟨199213904900360554754775287216751,199331000099986187975000832028870⟩,⟨10718706396247345411734462706996,10723848300864702949075652334388⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P338


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P339
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨16,by decide⟩,⟨9,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨231345245175570987867744615257622427532,231345245175570987867744615257622427533⟩,⟨1272398848465640433272595383916923351426,1272398848465640433272595383916923351432⟩,⟨511504337083187454175583344334603187273,511735682328363025163451088949860809704⟩,⟨462690490351141975735489230515244855064,462690490351141975735489230515244855066⟩⟩
def K : DyadicBox := ⟨1147105380348772310820281430960077803197,1148278532954899880157299990525033684720⟩
def obs : Array DyadicBox := #[⟨46164646853459953456998927930208305,46465305577631670715133888865271020⟩,⟨143328409851474182089355887982727952,144091014152926926069367686523801894⟩,⟨322149239771287190288563497111277099,323460928704762647017103292296027420⟩,⟨409781621090345232853891443135423768,410897987697832193175087946851813407⟩,⟨269068550444543067123591010452677344,269465397803084353430114816352793777⟩,⟨90954175469003143943206032575686923,91003786143166053780467857102241094⟩,⟨17551364485730988129551981020694977,17553241576215675212017850699933285⟩,⟨2203461582823523903589950619605209,2204443670244645760837978258586754⟩,⟨189251437803282748542044819675324,189371543123930944538933639013582⟩,⟨10660583538687487618978828456368,10666664289516422493204534143798⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P339
