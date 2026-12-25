import MathProofs.OrderValueStrongAverage.MixedDeficitStrict
import MathProofs.OrderValueStrongAverage.Multi53Cut0
import MathProofs.OrderValueStrongAverage.Multi53Cut1
import MathProofs.OrderValueStrongAverage.Multi53Cut2
import MathProofs.OrderValueStrongAverage.Multi53Cut3
import MathProofs.OrderValueStrongAverage.Multi53Cut4
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def multiP53:Fin 5→Fin 53→ℚ:=![(fun i=>Multi53Cut0.p (Multi53Cut0.rankBlock i)), (fun i=>Multi53Cut1.p (Multi53Cut1.rankBlock i)), (fun i=>Multi53Cut2.p (Multi53Cut2.rankBlock i)), (fun i=>Multi53Cut3.p (Multi53Cut3.rankBlock i)), (fun i=>Multi53Cut4.p (Multi53Cut4.rankBlock i))]
def multiQ53:Fin 5→Fin 53→ℚ:=![Multi53Cut0.q, Multi53Cut1.q, Multi53Cut2.q, Multi53Cut3.q, Multi53Cut4.q]
def multiCert53:List (MixedRow 53 5×ℚ):=[
  (.inl (.inl (.deficit 0)), (38644721012056884063467/45140537485839279279250:ℚ)),
  (.inl (.inl (.orderedY 0 1)), (7738159979853731883899/4199119766124584119000:ℚ)),
  (.inl (.inl (.strong 1)), (38644721012056884063467/90281074971678558558500:ℚ)),
  (.inl (.inl (.orderedY 1 2)), (754821268300287684331167/328623112896909953152940:ℚ)),
  (.inl (.inl (.deficit 2)), (38644721012056884063467/45140537485839279279250:ℚ)),
  (.inl (.inl (.orderedY 2 3)), (9273526178096844887629131/4107788911211374414411750:ℚ)),
  (.inl (.inl (.deficit 3)), (38644721012056884063467/45140537485839279279250:ℚ)),
  (.inl (.inl (.orderedY 3 4)), (4908246939743126481128/2430644326160576576575:ℚ)),
  (.inl (.inl (.strong 4)), (38644721012056884063467/90281074971678558558500:ℚ)),
  (.inl (.inl (.orderedY 4 5)), (130339272237886459120539/76423979743467430965800:ℚ)),
  (.inl (.inl (.deficit 5)), (38644721012056884063467/45140537485839279279250:ℚ)),
  (.inl (.inl (.orderedY 5 6)), (22595153911618152607410267/16431155644845497657647000:ℚ)),
  (.inl (.inl (.strong 6)), (510899726826296184489098439804534023/1534799621866198922668115530658082000:ℚ)),
  (.inl (.inl (.orderedX 6 7)), (146069668088817288023825513368016341/767399810933099461334057765329041000:ℚ)),
  (.inl (.inl (.orderedY 6 7)), (666664631508225219197941466731361219/767399810933099461334057765329041000:ℚ)),
  (.inl (.inl (.deficit 7)), (16083924716786296315708424038997089/59030754687161497025696751179157000:ℚ)),
  (.inl (.inl (.orderedX 7 8)), (64884177705194174979071/83832426759415804375750:ℚ)),
  (.inl (.inl (.strong 8)), (18092581621934921148700489/32862311289690995315294000:ℚ)),
  (.inl (.inl (.orderedX 8 9)), (1738279131334368589259883/3286231128969099531529400:ℚ)),
  (.inl (.inl (.strong 9)), (16054880713187928511143/30399917936809431374000:ℚ)),
  (.inl (.inl (.orderedX 9 10)), (270137402705219901242791/821557782242274882882350:ℚ)),
  (.inl (.inl (.strong 10)), (592216815890199616262287/1173653974631821261260500:ℚ)),
  (.inl (.inl (.orderedX 10 11)), (721838914391878642153443/4107788911211374414411750:ℚ)),
  (.inl (.inl (.strong 11)), (16807623019772450046803/34959905627330846080100:ℚ)),
  (.inl (.inl (.orderedX 11 12)), (57743423368505866186047/821557782242274882882350:ℚ)),
  (.inl (.inl (.strong 12)), (15023254827488871225912303/32862311289690995315294000:ℚ)),
  (.inl (.inl (.orderedX 12 13)), (122025900473816551945/10111480396827998558552:ℚ)),
  (.inl (.inl (.strong 13)), (1097305425896819822770201/2527870099206999639638000:ℚ)),
  (.inl (.inl (.strong 14)), (670302448585070111431/1570105651681366235800:ℚ)),
  (.inl (.inl (.strong 15)), (1925145937699368360729/4514053748583927927925:ℚ)),
  (.inl (.inl (.pair 16)), (292749262212553057949/1350374376704043120566500:ℚ)),
  (.inl (.inl (.strong 16)), (307346385788382887245501/725343950915314590475720:ℚ)),
  (.inl (.inl (.strong 17)), (161844125536314971542450487/410098310709812479999734000:ℚ)),
  (.inl (.inl (.orderedX 17 18)), (156178077659734750675358671/2665639019613781119998271000:ℚ)),
  (.inl (.inl (.deficit 18)), (153925283208578213063905897/272003981593242971428395000:ℚ)),
  (.inl (.inl (.pair 18)), (66754559694668944365904109/392005738178497223529157500:ℚ)),
  (.inl (.inl (.old 19)), (21323366299996975008734827/133207325028292253616934875:ℚ)),
  (.inl (.inl (.strong 19)), (122762025893694007204354717/667812722808505164799566840:ℚ)),
  (.inl (.inl (.old 20)), (18768270157998489053852138551/91913054269521654995685063750:ℚ)),
  (.inl (.inl (.strong 20)), (677638616699056640141999289551/5759884734223357046396263995000:ℚ)),
  (.inl (.inl (.deficit 21)), (620173137642878258035797686833/1727965420267007113918879198500:ℚ)),
  (.inl (.inl (.pair 21)), (422470234643835254343331250587/1727965420267007113918879198500:ℚ)),
  (.inl (.inl (.deficit 22)), (6632967791640922413759931199/1725182867255305009065547670000:ℚ)),
  (.inl (.inl (.old 22)), (1456121357968327250481449918341/5175548601765915027196643010000:ℚ)),
  (.inl (.inl (.mean 23)), (702511045359928653024470103833/14417599676347906147190648385000:ℚ)),
  (.inl (.inl (.old 23)), (11521935819919805363314069353037/43252799029043718441571945155000:ℚ)),
  (.inl (.inl (.mean 24)), (875719924482676466044326266372051/9198428593509964121907633669630000:ℚ)),
  (.inl (.inl (.old 24)), (5679636731391135222624825190411/22637642149737401448501149310000:ℚ)),
  (.inl (.inl (.mean 25)), (43373908741105838764891631020861/314476191231109884509662689560000:ℚ)),
  (.inl (.inl (.old 25)), (223265308354568359608578050123859/943428573693329653528988068680000:ℚ)),
  (.inl (.inl (.mean 26)), (3547328278975945978679469723283/20012121260161538105160352972000:ℚ)),
  (.inl (.inl (.old 26)), (13420621899839684826904964531381/60036363780484614315481058916000:ℚ)),
  (.inl (.inl (.mean 27)), (21207554313182233323507209661/99315738263828973226602248000:ℚ)),
  (.inl (.inl (.old 27)), (1161713839826987947005054359/5494062116722453838067358400:ℚ)),
  (.inl (.inl (.mean 28)), (18540048277723557225362694887357/75045454725605767894351323645000:ℚ)),
  (.inl (.inl (.old 28)), (45089764892835058295578933567633/225136364176817303683053970935000:ℚ)),
  (.inl (.inl (.mean 29)), (9449379131521166242083379948489/33982847422915819423857203160000:ℚ)),
  (.inl (.inl (.old 29)), (78946032470983458590167688126911/415636364634124252953330407880000:ℚ)),
  (.inl (.inl (.mean 30)), (1578819572536475781173779183097/5145974038327252655612662192800:ℚ)),
  (.inl (.inl (.old 30)), (1070910621654549724276677328391/5937662351916060756476148684000:ℚ)),
  (.inl (.inl (.mean 31)), (44344429540541590304436816801/132970905383133143555882744000:ℚ)),
  (.inl (.inl (.old 31)), (75414751157246311097191892499/439826840882671167146381384000:ℚ)),
  (.inl (.inl (.mean 32)), (329248643108661611306497652387/918923935415580831359403963000:ℚ)),
  (.inl (.inl (.old 32)), (9572168645250000155686752977/58654719281845584980387487000:ℚ)),
  (.inl (.inl (.mean 33)), (4040779647346125887157096298721/10594652431850226055673128044000:ℚ)),
  (.inl (.inl (.old 33)), (4942252800262149245211133600807/31783957295550678167019384132000:ℚ)),
  (.inl (.inl (.mean 34)), (187336782725880820194093015943/735739752211821253866189447500:ℚ)),
  (.inl (.inl (.pair 34)), (5075405988659230718324685457/17110226795623750089911382500:ℚ)),
  (.inl (.inl (.mean 35)), (259664849715756883479187932349163/922617649273623852348201567165000:ℚ)),
  (.inl (.inl (.pair 35)), (522607559263463742631212088068067/1845235298547247704696403134330000:ℚ)),
  (.inl (.inl (.mean 36)), (6249950750930979128840979468476273/20389850048947087136895254634346500:ℚ)),
  (.inl (.inl (.pair 36)), (1103826948750979670819886098274451/4077970009789417427379050926869300:ℚ)),
  (.inl (.inl (.mean 37)), (890183514395861545028778194461/2697486391058640504958250343000:ℚ)),
  (.inl (.inl (.pair 37)), (279394212079682254186267127881/1078994556423456201983300137200:ℚ)),
  (.inl (.inl (.mean 38)), (1392579590247387398198521803522623/3955967541964075479002234060715000:ℚ)),
  (.inl (.inl (.pair 38)), (1961620561172059619976829753604707/7911935083928150958004468121430000:ℚ)),
  (.inl (.inl (.mean 39)), (27817565697686893306627448440787/74640897018190103377400642655000:ℚ)),
  (.inl (.inl (.pair 39)), (1879869169442041672924096789765619/7911935083928150958004468121430000:ℚ)),
  (.inl (.inl (.mean 40)), (158163859014023428498137770338493/403369319150131002432138364591875:ℚ)),
  (.inl (.inl (.pair 40)), (735385547110916519707693930428313/3226954553201048019457106916735000:ℚ)),
  (.inl (.inl (.mean 41)), (190696208489634128455810014304573/464681455660950914801823396009840:ℚ)),
  (.inl (.inl (.pair 41)), (108138082267268520664819441004641/494341974107394590214705740436000:ℚ)),
  (.inl (.inl (.mean 42)), (11552020656793397435400913782131/27016363701218076441966476512200:ℚ)),
  (.inl (.inl (.pair 42)), (4367196955618347750822335562179/20781818231706212647666520394000:ℚ)),
  (.inl (.inl (.mean 43)), (510707932965862614977288170916021/1150696972459288441046720295890000:ℚ)),
  (.inl (.inl (.pair 43)), (35765323255079704334139753748243/177030303455275144776418507060000:ℚ)),
  (.inl (.inl (.mean 44)), (532112612093847953703725613472999/1158916236548283358482768298003500:ℚ)),
  (.inl (.inl (.pair 44)), (17327442412529948691690718360843/89147402811406412190982176769500:ℚ)),
  (.inl (.inl (.mean 45)), (5486170983007380576680510910567/11583370680142762203725820070000:ℚ)),
  (.inl (.inl (.pair 45)), (117167013241956911541742419129/626128144872581740741936220000:ℚ)),
  (.inl (.inl (.mean 46)), (2080767363692584460115416574109/4269827596456879897437230483250:ℚ)),
  (.inl (.inl (.pair 46)), (354122965511980855158189259/1964268014471250096578369400:ℚ)),
  (.inl (.inl (.mean 47)), (8268872779850278133657789511059/16528364889510502828789279290000:ℚ)),
  (.inl (.inl (.pair 47)), (249793798843410834791705260127/1437249120827000245981676460000:ℚ)),
  (.inl (.inl (.mean 48)), (38508818420881152105310468681/75128931315956831039951269500:ℚ)),
  (.inl (.inl (.pair 48)), (3148971648099360153806083741/18782232828989207759987817375:ℚ)),
  (.inl (.inl (.mean 49)), (284442142046004827368945680287/542597837281910446399648057500:ℚ)),
  (.inl (.inl (.pair 49)), (87808843108605484472435160389/542597837281910446399648057500:ℚ)),
  (.inl (.inl (.mean 50)), (2037382692554081596224420223204/3806164240933401219597531226875:ℚ)),
  (.inl (.inl (.pair 50)), (4759206763992728605789979842949/30449313927467209756780249815000:ℚ)),
  (.inl (.inl (.mean 51)), (9131369464375074994238044271/16730392267839126239989148250:ℚ)),
  (.inl (.inl (.pair 51)), (10108112794786234606441847141/66921569071356504959956593000:ℚ)),
  (.inl (.inl (.mean 52)), (5569675614471344972854907/10021199321856319999993500:ℚ)),
  (.inl (.inl (.pair 52)), (41816218914202557354877/286319980624466285714100:ℚ)),
  (.inr 0, (1838734539301726187/36731395765448260695:ℚ)),
  (.inr 1, (1170326025999292095127511/7925165950353116727553200:ℚ)),
  (.inr 2, (452566624205803138080787/2641721983451038909184400:ℚ)),
  (.inr 3, (245081704070992628842799/3962582975176558363776600:ℚ)),
  (.inr 4, (4269009549738941911/7501269226370897320:ℚ))]

theorem multiCert53_valid:mixedCertValid multiCert53:=by
  unfold multiCert53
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
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  exact mixed_valid_nil

theorem multiCert53_eq:∀ k,mixedVector multiP53 multiQ53 multiCert53 k=target (24173577660455685563/3982988601691701112875:ℚ) k:=by
  intro k
  rw [←targetFast_eq]
  rcases k with k|⟨k|⟨k|k⟩⟩ <;> fin_cases k <;> decide +kernel

theorem cuts53 {F:ℝ→ℝ}{c:Fin 53→NNReal}{B:ℝ}
    (M:Recurrences F c B univ)(hF:StageShape F)(muB:F 0≤B)
    (act:∀ i:Fin 53,B≤F (c i))(sort:Antitone c):
    ∀ j,(∑ r∈range 53,subsetAvg univ (r+1) (subsetG M))≤
      (∑ i:Fin 53,(multiP53 j i:ℝ)*deficit F B (c i))+
      (∑ i:Fin 53,(multiQ53 j i:ℝ)*surplus F B (c i)):=by
  intro j
  fin_cases j
  · exact Multi53Cut0.cut_bound M hF muB act sort
  · exact Multi53Cut1.cut_bound M hF muB act sort
  · exact Multi53Cut2.cut_bound M hF muB act sort
  · exact Multi53Cut3.cut_bound M hF muB act sort
  · exact Multi53Cut4.cut_bound M hF muB act sort

theorem strong_active_53_sorted {F:ℝ→ℝ}{c:Fin 53→NNReal}{B:ℝ}
    (M:Recurrences F c B univ)(hF:StageShape F)(muB:F 0≤B)
    (bounds:∀ i∈(univ:Finset (Fin 53)),(c i:ℝ)≤B)
    (act:∀ i:Fin 53,B≤F (c i))(sorted:Antitone c):
    3958815024031245427312*M.RB univ≤3982988601691701112875*M.HB univ:=by
  have H:=mixed_sorted_bound (by decide : 0<53) (24173577660455685563/3982988601691701112875:ℚ) multiP53 multiQ53 multiCert53 multiCert53_valid multiCert53_eq M hF muB bounds act sorted (cuts53 M hF muB act sorted)
  norm_num at H
  linarith only [H]

theorem strong_active_53_sorted_strict {F:ℝ→ℝ}{c:Fin 53→NNReal}{B:ℝ}
    (M:Recurrences F c B univ)(hF:StageShape F)(muB:F 0<B)
    (bounds:∀ i∈(univ:Finset (Fin 53)),(c i:ℝ)≤B)
    (act:∀ i:Fin 53,B≤F (c i))(sorted:Antitone c)
    (strict:∀ t>0,F t<F 0+t):
    3958815024031245427312*M.RB univ<3982988601691701112875*M.HB univ:=by
  have witness:∃ a∈multiCert53,0<a.2 ∧ dot (mixedCoeff multiP53 multiQ53 a.1)
    (value B (F B) (F 0) (fun i=>deficit F B (c i)) (fun i=>surplus F B (c i))
      (fun i=>subsetAvg univ (i.val+1) (subsetG M)))<0:=by
    refine ⟨(.inl (.inl (.deficit 0)), (38644721012056884063467/45140537485839279279250:ℚ)), ?_,by decide +kernel,?_⟩
    · simp [multiCert53]
    · simpa only [Prod.fst] using mixed_deficit_strict multiP53 multiQ53 M hF muB strict 0 (act 0)
  have H:=mixed_sorted_strict (by decide : 0<53) (24173577660455685563/3982988601691701112875:ℚ) multiP53 multiQ53 multiCert53 multiCert53_valid multiCert53_eq M hF muB.le bounds act sorted (cuts53 M hF muB.le act sorted) witness
  norm_num at H
  linarith only [H]

#print axioms strong_active_53_sorted
#print axioms strong_active_53_sorted_strict
end
end StrongAverage
end HeterogeneousSure
end OrderValue
