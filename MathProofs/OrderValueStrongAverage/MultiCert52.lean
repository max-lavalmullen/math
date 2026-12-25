import MathProofs.OrderValueStrongAverage.MixedDeficitStrict
import MathProofs.OrderValueStrongAverage.Multi52Cut0
import MathProofs.OrderValueStrongAverage.Multi52Cut1
import MathProofs.OrderValueStrongAverage.Multi52Cut2
import MathProofs.OrderValueStrongAverage.Multi52Cut3
import MathProofs.OrderValueStrongAverage.Multi52Cut4
import MathProofs.OrderValueStrongAverage.Multi52Cut5
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def multiP52:Fin 6→Fin 52→ℚ:=![(fun i=>Multi52Cut0.p (Multi52Cut0.rankBlock i)), (fun i=>Multi52Cut1.p (Multi52Cut1.rankBlock i)), (fun i=>Multi52Cut2.p (Multi52Cut2.rankBlock i)), (fun i=>Multi52Cut3.p (Multi52Cut3.rankBlock i)), (fun i=>Multi52Cut4.p (Multi52Cut4.rankBlock i)), (fun i=>Multi52Cut5.p (Multi52Cut5.rankBlock i))]
def multiQ52:Fin 6→Fin 52→ℚ:=![Multi52Cut0.q, Multi52Cut1.q, Multi52Cut2.q, Multi52Cut3.q, Multi52Cut4.q, Multi52Cut5.q]
def multiCert52:List (MixedRow 52 6×ℚ):=[
  (.inl (.inl (.deficit 0)), (571211489791506036082424942139/668562184386578339078463424000:ℚ)),
  (.inl (.inl (.orderedY 0 1)), (298033486131067100021542493397/167140546096644584769615856000:ℚ)),
  (.inl (.inl (.deficit 1)), (571211489791506036082424942139/668562184386578339078463424000:ℚ)),
  (.inl (.inl (.orderedY 1 2)), (184730574568695928428712209593/83570273048322292384807928000:ℚ)),
  (.inl (.inl (.deficit 2)), (571211489791506036082424942139/668562184386578339078463424000:ℚ)),
  (.inl (.inl (.orderedY 2 3)), (103086514456115750366629603353/47754441741898452791318816000:ℚ)),
  (.inl (.inl (.deficit 3)), (571211489791506036082424942139/668562184386578339078463424000:ℚ)),
  (.inl (.inl (.orderedY 3 4)), (160122622211283960700680262503/83570273048322292384807928000:ℚ)),
  (.inl (.inl (.orderedX 4 5)), (571211489791506036082424942139/668562184386578339078463424000:ℚ)),
  (.inl (.inl (.orderedY 4 5)), (3503135852515835797544819156587/4679935290706048373549243968000:ℚ)),
  (.inl (.inl (.strong 5)), (28864648691267534826201101211/133712436877315667815692684800:ℚ)),
  (.inl (.inl (.orderedX 5 6)), (15246008797684584355407837003/11938610435474613197829704000:ℚ)),
  (.inl (.inl (.deficit 6)), (43542504309578549501221191720998271875044259/55340756423809762900322545116789395810304000:ℚ)),
  (.inl (.inl (.strong 6)), (20831023916791494996515731082758056010263229/110681512847619525800645090233578791620608000:ℚ)),
  (.inl (.inl (.orderedX 6 7)), (6605126852483826632165206873/6822063105985493255902688000:ℚ)),
  (.inl (.inl (.strong 7)), (151100818162189958366158286361/267424873754631335631385369600:ℚ)),
  (.inl (.inl (.orderedX 7 8)), (28938114407748203387738986493/41785136524161146192403964000:ℚ)),
  (.inl (.inl (.strong 8)), (8002466402149411482470498600773/14708368056504723459726195328000:ℚ)),
  (.inl (.inl (.orderedX 8 9)), (843492030330209677669559346381/1838546007063090432465774416000:ℚ)),
  (.inl (.inl (.strong 9)), (7661381924805988239782304377493/14708368056504723459726195328000:ℚ)),
  (.inl (.inl (.orderedX 9 10)), (49847966638896525169895289/183670929776532510735841600:ℚ)),
  (.inl (.inl (.strong 10)), (664167087561417603920117593901/1337124368773156678156926848000:ℚ)),
  (.inl (.inl (.orderedX 10 11)), (44245500397835891890363100099/334281092193289169539231712000:ℚ)),
  (.inl (.inl (.strong 11)), (4420979497131421572155649964111/9359870581412096747098487936000:ℚ)),
  (.inl (.inl (.orderedX 11 12)), (24617242122352895860801004031/584991911338256046693655496000:ℚ)),
  (.inl (.inl (.strong 12)), (322724489655335801497183279017/719990044724007442084499072000:ℚ)),
  (.inl (.inl (.strong 13)), (43933089328970263963175519051/102855720674858206012071296000:ℚ)),
  (.inl (.inl (.strong 14)), (1247644364883277335677/2930738983124561190400:ℚ)),
  (.inl (.inl (.strong 15)), (1246369891124426695917/2930738983124561190400:ℚ)),
  (.inl (.inl (.pair 16)), (48064146740605982958529/2004625464457199854233600:ℚ)),
  (.inl (.inl (.strong 16)), (100085346681824069754847/250578183057149981779200:ℚ)),
  (.inl (.inl (.pair 17)), (5665560745279923287935991/70161891256001994898176000:ℚ)),
  (.inl (.inl (.strong 17)), (6010145365388006411742421/17540472814000498724544000:ℚ)),
  (.inl (.inl (.pair 18)), (908724974335100366794141/6866171923901511013884000:ℚ)),
  (.inl (.inl (.strong 18)), (127895860727448414591163151/439435003129696704888576000:ℚ)),
  (.inl (.inl (.pair 19)), (61907898753182765570465719/345270359601904553841024000:ℚ)),
  (.inl (.inl (.strong 19)), (3919887931525862128702159/16059086493111839713536000:ℚ)),
  (.inl (.inl (.deficit 20)), (39786780072840291472841602027/98824049592722903410497536000:ℚ)),
  (.inl (.inl (.pair 20)), (131688873373363893745181904719/592944297556337420462985216000:ℚ)),
  (.inl (.inl (.deficit 21)), (232845364699495247379885379297/3676254644849292006870508339200:ℚ)),
  (.inl (.inl (.old 21)), (2880164883839875877850077834623/11028763934547876020611525017600:ℚ)),
  (.inl (.inl (.mean 22)), (26166801169585333762108850747/88145491804250927274708480000:ℚ)),
  (.inl (.inl (.strong 22)), (48473789828001889509069934753/176290983608501854549416960000:ℚ)),
  (.inl (.inl (.mean 23)), (311617799688800295464391692681/4392026876372743968152432640000:ℚ)),
  (.inl (.inl (.old 23)), (2650277903060103255878321722137/10248062711536402592355676160000:ℚ)),
  (.inl (.inl (.mean 24)), (1663688283568957883498207939233/14347287796150963629297946624000:ℚ)),
  (.inl (.inl (.old 24)), (31456291164800670269123268469501/129125590165358672663681519616000:ℚ)),
  (.inl (.inl (.mean 25)), (10938667048581210876645392525527/69529163935193131434290049024000:ℚ)),
  (.inl (.inl (.old 25)), (47937831130315590839660433476873/208587491805579394302870147072000:ℚ)),
  (.inl (.inl (.mean 26)), (194097951378592914415293331861/993273770502759020489857843200:ℚ)),
  (.inl (.inl (.old 26)), (646994879748504252960504182459/2979821311508277061469573529600:ℚ)),
  (.inl (.inl (.mean 27)), (227975581325735780100937783/988866252349430131901952000:ℚ)),
  (.inl (.inl (.old 27)), (666071992052009506682139793/3242561432122549967399424000:ℚ)),
  (.inl (.inl (.mean 28)), (77320178710990250103075599161/293992236512444530377547776000:ℚ)),
  (.inl (.inl (.old 28)), (7380050166135928648532444872877/37924998510105344418703663104000:ℚ)),
  (.inl (.inl (.mean 29)), (740906529110372422149222302807/2528333234007022961246910873600:ℚ)),
  (.inl (.inl (.old 29)), (107696695463948419880285909581/583461515540082221826210201600:ℚ)),
  (.inl (.inl (.mean 30)), (45533181040047354917764171393/141896252928965574355693977600:ℚ)),
  (.inl (.inl (.old 30)), (74622937692395097564492616367/425688758786896723067081932800:ℚ)),
  (.inl (.inl (.mean 31)), (688834636654074933806780682071/1986547541005518040979715686400:ℚ)),
  (.inl (.inl (.old 31)), (993351025600119400944814346569/5959642623016554122939147059200:ℚ)),
  (.inl (.inl (.mean 32)), (5531078514651404387805925636379/26073436475697424287858768384000:ℚ)),
  (.inl (.inl (.pair 32)), (16547608302434896255808759114521/52146872951394848575717536768000:ℚ)),
  (.inl (.inl (.mean 33)), (1262287680087536425981668679/3210322464456234713929728000:ℚ)),
  (.inl (.inl (.old 33)), (18930295080168630133490303573/125202576113793153843259392000:ℚ)),
  (.inl (.inl (.mean 34)), (15665818583304403239739265813713/37832045082384497986304879616000:ℚ)),
  (.inl (.inl (.old 34)), (16369923072860032988250668922887/113496135247153493958914638848000:ℚ)),
  (.inl (.inl (.mean 35)), (338954355059950519630862786880937/1145601615150955579647794635872000:ℚ)),
  (.inl (.inl (.pair 35)), (2524511787863115259591829697446927/9164812921207644637182357086976000:ℚ)),
  (.inl (.inl (.mean 36)), (329952666754715220388885325555857/1030422209519562207856178526535680:ℚ)),
  (.inl (.inl (.pair 36)), (542597036256535381046767015799711/2060844419039124415712357053071360:ℚ)),
  (.inl (.inl (.mean 37)), (9490835217282340946075813786491/27669769321148286999360325632000:ℚ)),
  (.inl (.inl (.pair 37)), (13939607935543937287964259826709/55339538642296573998720651264000:ℚ)),
  (.inl (.inl (.mean 38)), (316171649261064814416036587329/867703648947722723865429792000:ℚ)),
  (.inl (.inl (.pair 38)), (1674359375360085957881964283109/6941629191581781790923438336000:ℚ)),
  (.inl (.inl (.mean 39)), (14077028116523401727207096350327/22866543219328222370100738048000:ℚ)),
  (.inl (.inl (.strong 39)), (5286098289905225575214338404473/45733086438656444740201476096000:ℚ)),
  (.inl (.inl (.mean 40)), (11744745317827784825746193624959/29120980998830889464361741312000:ℚ)),
  (.inl (.inl (.pair 40)), (12914567231125745763226051681241/58241961997661778928723482624000:ℚ)),
  (.inl (.inl (.mean 41)), (188830276296418215567397176344659/448463107381995697751170816204800:ℚ)),
  (.inl (.inl (.pair 41)), (190923136957466155502775401370821/896926214763991395502341632409600:ℚ)),
  (.inl (.inl (.mean 42)), (368212084911600868521742078963/841078595990239493156734464000:ℚ)),
  (.inl (.inl (.pair 42)), (26461816835798197814989281149/129396707075421460485651456000:ℚ)),
  (.inl (.inl (.mean 43)), (2518467012146654372424334095477/5552676286491118135377330304000:ℚ)),
  (.inl (.inl (.pair 43)), (1637606663063515573481317131661/8329014429736677203065995456000:ℚ)),
  (.inl (.inl (.mean 44)), (7044669969684887601978379761421/15038220531001155478284822528000:ℚ)),
  (.inl (.inl (.pair 44)), (270929648267901202582353473399/1432211479142967188408078336000:ℚ)),
  (.inl (.inl (.mean 45)), (1294604544228678653908467685633/2682980874346532986380650496000:ℚ)),
  (.inl (.inl (.pair 45)), (977312873183595303945698013967/5365961748693065972761300992000:ℚ)),
  (.inl (.inl (.mean 46)), (9906667640553046153096089163/19979644808963543515600588800:ℚ)),
  (.inl (.inl (.pair 46)), (7011866318900057788371102217/39959289617927087031201177600:ℚ)),
  (.inl (.inl (.mean 47)), (49154176726802631429711623953/96675700688533275075486720000:ℚ)),
  (.inl (.inl (.pair 47)), (32709697270551097319323173047/193351401377066550150973440000:ℚ)),
  (.inl (.inl (.mean 48)), (12577291776357852396971496143/24168925172133318768871680000:ℚ)),
  (.inl (.inl (.pair 48)), (7888676722980579790287203107/48337850344266637537743360000:ℚ)),
  (.inl (.inl (.mean 49)), (3037554015428534268925072313/5712655040686057163551488000:ℚ)),
  (.inl (.inl (.pair 49)), (1799856720778731520790620237/11425310081372114327102976000:ℚ)),
  (.inl (.inl (.mean 50)), (301926302723321859486276239/556563818302134245713656000:ℚ)),
  (.inl (.inl (.pair 50)), (2709848833455823391011689151/17810042185668295862836992000:ℚ)),
  (.inl (.inl (.mean 51)), (171702706525005652978741/310658332211203486182400:ℚ)),
  (.inl (.inl (.pair 51)), (137038806619031193100811/931974996633610458547200:ℚ)),
  (.inr 0, (75977169278651243320777467/1297827964852049888995978240:ℚ)),
  (.inr 1, (282392911312285/1001050007971248:ℚ)),
  (.inr 2, (84038145693215620781933/20932709110516933693483520:ℚ)),
  (.inr 3, (53815302059788909253159548621/338733098826385021027950320640:ℚ)),
  (.inr 4, (135068230117500190769191/1174981611535634577325280:ℚ)),
  (.inr 5, (7179656026662828438311422751/18818505490354723390441684480:ℚ))]

theorem multiCert52_valid:mixedCertValid multiCert52:=by
  unfold multiCert52
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  exact mixed_valid_nil

theorem multiCert52_eq:∀ k,mixedVector multiP52 multiQ52 multiCert52 k=target (1761782230851691271/285531555341179674800:ℚ) k:=by
  intro k
  rw [←targetFast_eq]
  rcases k with k|⟨k|⟨k|k⟩⟩ <;> fin_cases k <;> decide +kernel

theorem cuts52 {F:ℝ→ℝ}{c:Fin 52→NNReal}{B:ℝ}
    (M:Recurrences F c B univ)(hF:StageShape F)(muB:F 0≤B)
    (act:∀ i:Fin 52,B≤F (c i))(sort:Antitone c):
    ∀ j,(∑ r∈range 52,subsetAvg univ (r+1) (subsetG M))≤
      (∑ i:Fin 52,(multiP52 j i:ℝ)*deficit F B (c i))+
      (∑ i:Fin 52,(multiQ52 j i:ℝ)*surplus F B (c i)):=by
  intro j
  fin_cases j
  · exact Multi52Cut0.cut_bound M hF muB act sort
  · exact Multi52Cut1.cut_bound M hF muB act sort
  · exact Multi52Cut2.cut_bound M hF muB act sort
  · exact Multi52Cut3.cut_bound M hF muB act sort
  · exact Multi52Cut4.cut_bound M hF muB act sort
  · exact Multi52Cut5.cut_bound M hF muB act sort

theorem strong_active_52_sorted {F:ℝ→ℝ}{c:Fin 52→NNReal}{B:ℝ}
    (M:Recurrences F c B univ)(hF:StageShape F)(muB:F 0≤B)
    (bounds:∀ i∈(univ:Finset (Fin 52)),(c i:ℝ)≤B)
    (act:∀ i:Fin 52,B≤F (c i))(sorted:Antitone c):
    283769773110327983529*M.RB univ≤285531555341179674800*M.HB univ:=by
  have H:=mixed_sorted_bound (by decide : 0<52) (1761782230851691271/285531555341179674800:ℚ) multiP52 multiQ52 multiCert52 multiCert52_valid multiCert52_eq M hF muB bounds act sorted (cuts52 M hF muB act sorted)
  norm_num at H
  linarith only [H]

theorem strong_active_52_sorted_strict {F:ℝ→ℝ}{c:Fin 52→NNReal}{B:ℝ}
    (M:Recurrences F c B univ)(hF:StageShape F)(muB:F 0<B)
    (bounds:∀ i∈(univ:Finset (Fin 52)),(c i:ℝ)≤B)
    (act:∀ i:Fin 52,B≤F (c i))(sorted:Antitone c)
    (strict:∀ t>0,F t<F 0+t):
    283769773110327983529*M.RB univ<285531555341179674800*M.HB univ:=by
  have witness:∃ a∈multiCert52,0<a.2 ∧ dot (mixedCoeff multiP52 multiQ52 a.1)
    (value B (F B) (F 0) (fun i=>deficit F B (c i)) (fun i=>surplus F B (c i))
      (fun i=>subsetAvg univ (i.val+1) (subsetG M)))<0:=by
    refine ⟨(.inl (.inl (.deficit 0)), (571211489791506036082424942139/668562184386578339078463424000:ℚ)), ?_,by decide +kernel,?_⟩
    · simp [multiCert52]
    · simpa only [Prod.fst] using mixed_deficit_strict multiP52 multiQ52 M hF muB strict 0 (act 0)
  have H:=mixed_sorted_strict (by decide : 0<52) (1761782230851691271/285531555341179674800:ℚ) multiP52 multiQ52 multiCert52 multiCert52_valid multiCert52_eq M hF muB.le bounds act sorted (cuts52 M hF muB.le act sorted) witness
  norm_num at H
  linarith only [H]

#print axioms strong_active_52_sorted
#print axioms strong_active_52_sorted_strict
end
end StrongAverage
end HeterogeneousSure
end OrderValue
