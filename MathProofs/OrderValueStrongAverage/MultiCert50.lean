import MathProofs.OrderValueStrongAverage.MixedDeficitStrict
import MathProofs.OrderValueStrongAverage.Multi50Cut0
import MathProofs.OrderValueStrongAverage.Multi50Cut1
import MathProofs.OrderValueStrongAverage.Multi50Cut2
import MathProofs.OrderValueStrongAverage.Multi50Cut3
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def multiP50:Fin 4→Fin 50→ℚ:=![(fun i=>Multi50Cut0.p (Multi50Cut0.rankBlock i)), (fun i=>Multi50Cut1.p (Multi50Cut1.rankBlock i)), (fun i=>Multi50Cut2.p (Multi50Cut2.rankBlock i)), (fun i=>Multi50Cut3.p (Multi50Cut3.rankBlock i))]
def multiQ50:Fin 4→Fin 50→ℚ:=![Multi50Cut0.q, Multi50Cut1.q, Multi50Cut2.q, Multi50Cut3.q]
def multiCert50:List (MixedRow 50 4×ℚ):=[
  (.inl (.inl (.deficit 0)), (160368824055707367/188311439399578600:ℚ)),
  (.inl (.inl (.orderedY 0 1)), (2274375104444593/1345081709996990:ℚ)),
  (.inl (.inl (.deficit 1)), (160368824055707367/188311439399578600:ℚ)),
  (.inl (.inl (.orderedY 1 2)), (785647480070034459/376622878799157200:ℚ)),
  (.inl (.inl (.deficit 2)), (160368824055707367/188311439399578600:ℚ)),
  (.inl (.inl (.orderedY 2 3)), (16582544550796527/8187453886938200:ℚ)),
  (.inl (.inl (.orderedX 3 4)), (160368824055707367/188311439399578600:ℚ)),
  (.inl (.inl (.orderedY 3 4)), (86962541616659/93177357446600:ℚ)),
  (.inl (.inl (.strong 4)), (73600810103107827/659090037898525100:ℚ)),
  (.inl (.inl (.orderedX 4 5)), (195076029636747183/131818007579705020:ℚ)),
  (.inl (.inl (.deficit 5)), (4197425304685086147078112707/3970464661296606036384174200:ℚ)),
  (.inl (.inl (.strong 5)), (1731033122174039409718872477/31763717290372848291073393600:ℚ)),
  (.inl (.inl (.orderedX 5 6)), (125398993001510559/107606536799759200:ℚ)),
  (.inl (.inl (.strong 6)), (202233867035597059/352583120577934400:ℚ)),
  (.inl (.inl (.orderedX 6 7)), (73540397641779341/84547993199810800:ℚ)),
  (.inl (.inl (.strong 7)), (13830160441026166117/24857110000744375200:ℚ)),
  (.inl (.inl (.orderedX 7 8)), (67541253571357886/110969241074751675:ℚ)),
  (.inl (.inl (.strong 8)), (141480692750912771/264437340433450800:ℚ)),
  (.inl (.inl (.orderedX 8 9)), (3514331644263021/9006199275632020:ℚ)),
  (.inl (.inl (.strong 9)), (4238105845287799719/8285703333581458400:ℚ)),
  (.inl (.inl (.orderedX 9 10)), (181320168059750403/828570333358145840:ℚ)),
  (.inl (.inl (.strong 10)), (4035017209876440061/8285703333581458400:ℚ)),
  (.inl (.inl (.orderedX 10 11)), (9084039991997137/94155719699789300:ℚ)),
  (.inl (.inl (.strong 11)), (1218569544923640653/2636360151594100400:ℚ)),
  (.inl (.inl (.orderedX 11 12)), (15594391677135417/659090037898525100:ℚ)),
  (.inl (.inl (.strong 12)), (1153770551744222403/2636360151594100400:ℚ)),
  (.inl (.inl (.strong 13)), (181400717214828373/430426147199036800:ℚ)),
  (.inl (.inl (.orderedX 13 14)), (8621058991460201/1506491515196628800:ℚ)),
  (.inl (.inl (.strong 14)), (1282040392356304541/3012983030393257600:ℚ)),
  (.inl (.inl (.pair 15)), (4660294678300897/197727011369557530:ℚ)),
  (.inl (.inl (.strong 15)), (1576292819169391213/3954540227391150600:ℚ)),
  (.inl (.inl (.strong 16)), (81463640058467038571/212886082241223607300:ℚ)),
  (.inl (.inl (.orderedX 16 17)), (16822081287578308331/212886082241223607300:ℚ)),
  (.inl (.inl (.deficit 17)), (12436208001818640321973/24588342498861326643150:ℚ)),
  (.inl (.inl (.pair 17)), (23496095261139210097/112532459949022089900:ℚ)),
  (.inl (.inl (.old 18)), (113156746003161465151/642045662964963241600:ℚ)),
  (.inl (.inl (.strong 18)), (8713433791945777195809/55215927014986838777600:ℚ)),
  (.inl (.inl (.deficit 19)), (522138516066324541491593/1283770303098444001579200:ℚ)),
  (.inl (.inl (.pair 19)), (561806896159118146821799/2567540606196888003158400:ℚ)),
  (.inl (.inl (.deficit 20)), (4852398708363130113369223/14763358485632106018160800:ℚ)),
  (.inl (.inl (.pair 20)), (1522594706445892160446957/5905343394252842407264320:ℚ)),
  (.inl (.inl (.mean 21)), (74559717337965871101147/4077499010317438805015840:ℚ)),
  (.inl (.inl (.old 21)), (5613762296138074922014219/20387495051587194025079200:ℚ)),
  (.inl (.inl (.mean 22)), (599386511237331090695157/8864128283298780010904000:ℚ)),
  (.inl (.inl (.old 22)), (2294999492646114871441961/8864128283298780010904000:ℚ)),
  (.inl (.inl (.mean 23)), (500770652398915777407369/4432064141649390005452000:ℚ)),
  (.inl (.inl (.old 23)), (1080473947396307358367717/4432064141649390005452000:ℚ)),
  (.inl (.inl (.mean 24)), (18749060709841052875157/121146784547712988384320:ℚ)),
  (.inl (.inl (.old 24)), (19632054286657463956346857/85408483106137656810945600:ℚ)),
  (.inl (.inl (.mean 25)), (11005157920487989522671623/56938988737425104540630400:ℚ)),
  (.inl (.inl (.old 25)), (37071009186452233241345881/170816966212275313621891200:ℚ)),
  (.inl (.inl (.mean 26)), (61267089381103497997541/2588135851701141115483200:ℚ)),
  (.inl (.inl (.pair 26)), (2124013233661633900366891/5176271703402282230966400:ℚ)),
  (.inl (.inl (.mean 27)), (903147836226661359423897/3450847802268188153977600:ℚ)),
  (.inl (.inl (.old 27)), (670186420387885057242893/3450847802268188153977600:ℚ)),
  (.inl (.inl (.mean 28)), (60934371268662132269771/208567724312912470844800:ℚ)),
  (.inl (.inl (.old 28)), (2450400105260342970491/13312833466781647075200:ℚ)),
  (.inl (.inl (.mean 29)), (2271888718293245049416983/7091302626639024008723200:ℚ)),
  (.inl (.inl (.old 29)), (3715619273047295514599849/21273907879917072026169600:ℚ)),
  (.inl (.inl (.mean 30)), (31917984749378427391557/92094839307000311801600:ℚ)),
  (.inl (.inl (.old 30)), (106964338352678838026271/644663875149002182611200:ℚ)),
  (.inl (.inl (.mean 31)), (41847604503148400741181/112816178151075381956960:ℚ)),
  (.inl (.inl (.old 31)), (89013674083327604628781/564080890755376909784800:ℚ)),
  (.inl (.inl (.mean 32)), (143666454149953719464301/364993517547596823978400:ℚ)),
  (.inl (.inl (.old 32)), (1275303133549366056827/8488221338316205208800:ℚ)),
  (.inl (.inl (.mean 33)), (223782994408356312030357/539555634635577913707200:ℚ)),
  (.inl (.inl (.old 33)), (355408674230250054022083/2481955919323658403053120:ℚ)),
  (.inl (.inl (.mean 34)), (34695698062486331142892283/79854233926065531228665600:ℚ)),
  (.inl (.inl (.old 34)), (752763514320014389793836979/5509942140898521654777926400:ℚ)),
  (.inl (.inl (.mean 35)), (2257949925516742139281024787/4985185746527233878132409600:ℚ)),
  (.inl (.inl (.old 35)), (1951268192395657877222808109/14955557239581701634397228800:ℚ)),
  (.inl (.inl (.mean 36)), (5818430886314327130446673/16841843738267682020717600:ℚ)),
  (.inl (.inl (.pair 36)), (8401900593119456709093303/33683687476535364041435200:ℚ)),
  (.inl (.inl (.mean 37)), (115350362613111769539533/314273639135138564022960:ℚ)),
  (.inl (.inl (.pair 37)), (750025525924674572737883/3142736391351385640229600:ℚ)),
  (.inl (.inl (.mean 38)), (21831294583537653398343713/56372834019865479921618450:ℚ)),
  (.inl (.inl (.pair 38)), (51533684905473941119563143/225491336079461919686473800:ℚ)),
  (.inl (.inl (.mean 39)), (891384323710282184938451/1425519940732230526753570:ℚ)),
  (.inl (.inl (.strong 39)), (3122467277817198002095447/28510398814644610535071400:ℚ)),
  (.inl (.inl (.mean 40)), (735548724069077697900958979/1734266698627406309133367600:ℚ)),
  (.inl (.inl (.pair 40)), (728771199063143253786407497/3468533397254812618266735200:ℚ)),
  (.inl (.inl (.mean 41)), (6920432655557935247920191/15694721254546663431071200:ℚ)),
  (.inl (.inl (.pair 41)), (6331331354688408206264121/31389442509093326862142400:ℚ)),
  (.inl (.inl (.mean 42)), (3040538859650170564711/6656416733390823537600:ℚ)),
  (.inl (.inl (.pair 42)), (24249887584057872256571/125140634587747482506880:ℚ)),
  (.inl (.inl (.mean 43)), (1131451150911097346487797/2398528829598493414715200:ℚ)),
  (.inl (.inl (.pair 43)), (178747075114346510032991/959411531839397365886080:ℚ)),
  (.inl (.inl (.mean 44)), (91382987640428672812429/188093751375632687138400:ℚ)),
  (.inl (.inl (.pair 44)), (1926659597276152259833/10748214364321867836480:ℚ)),
  (.inl (.inl (.mean 45)), (18455111496309915258233/36971326130898816221950:ℚ)),
  (.inl (.inl (.pair 45)), (25522907368404441972173/147885304523595264887800:ℚ)),
  (.inl (.inl (.mean 46)), (2649278676118893425567/5176493157655016135400:ℚ)),
  (.inl (.inl (.pair 46)), (1721468953822407736987/10352986315310032270800:ℚ)),
  (.inl (.inl (.mean 47)), (484128889727053221383/924373778152681452750:ℚ)),
  (.inl (.inl (.pair 47)), (592723516953501115289/3697495112610725811000:ℚ)),
  (.inl (.inl (.mean 48)), (52457104454083355434/98039643137405608625:ℚ)),
  (.inl (.inl (.pair 48)), (121288826876189393609/784317145099244869000:ℚ)),
  (.inl (.inl (.mean 49)), (719464241505420221/1318180075797050200:ℚ)),
  (.inl (.inl (.pair 49)), (393534900318185881/2636360151594100400:ℚ)),
  (.inr 0, (4543269050997583/18397400447337184:ℚ)),
  (.inr 1, (19445220578884173/128781803131360288:ℚ)),
  (.inr 2, (45014964220745/707592324897584:ℚ)),
  (.inr 3, (1333480302063797/2476573137141544:ℚ))]

theorem multiCert50_valid:mixedCertValid multiCert50:=by
  unfold multiCert50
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

theorem multiCert50_eq:∀ k,mixedVector multiP50 multiQ50 multiCert50 k=target (480770503677209/75324575759831440:ℚ) k:=by
  intro k
  rw [←targetFast_eq]
  rcases k with k|⟨k|⟨k|k⟩⟩ <;> fin_cases k <;> decide +kernel

theorem cuts50 {F:ℝ→ℝ}{c:Fin 50→NNReal}{B:ℝ}
    (M:Recurrences F c B univ)(hF:StageShape F)(muB:F 0≤B)
    (act:∀ i:Fin 50,B≤F (c i))(sort:Antitone c):
    ∀ j,(∑ r∈range 50,subsetAvg univ (r+1) (subsetG M))≤
      (∑ i:Fin 50,(multiP50 j i:ℝ)*deficit F B (c i))+
      (∑ i:Fin 50,(multiQ50 j i:ℝ)*surplus F B (c i)):=by
  intro j
  fin_cases j
  · exact Multi50Cut0.cut_bound M hF muB act sort
  · exact Multi50Cut1.cut_bound M hF muB act sort
  · exact Multi50Cut2.cut_bound M hF muB act sort
  · exact Multi50Cut3.cut_bound M hF muB act sort

theorem strong_active_50_sorted {F:ℝ→ℝ}{c:Fin 50→NNReal}{B:ℝ}
    (M:Recurrences F c B univ)(hF:StageShape F)(muB:F 0≤B)
    (bounds:∀ i∈(univ:Finset (Fin 50)),(c i:ℝ)≤B)
    (act:∀ i:Fin 50,B≤F (c i))(sorted:Antitone c):
    74843805256154231*M.RB univ≤75324575759831440*M.HB univ:=by
  have H:=mixed_sorted_bound (by decide : 0<50) (480770503677209/75324575759831440:ℚ) multiP50 multiQ50 multiCert50 multiCert50_valid multiCert50_eq M hF muB bounds act sorted (cuts50 M hF muB act sorted)
  norm_num at H
  linarith only [H]

theorem strong_active_50_sorted_strict {F:ℝ→ℝ}{c:Fin 50→NNReal}{B:ℝ}
    (M:Recurrences F c B univ)(hF:StageShape F)(muB:F 0<B)
    (bounds:∀ i∈(univ:Finset (Fin 50)),(c i:ℝ)≤B)
    (act:∀ i:Fin 50,B≤F (c i))(sorted:Antitone c)
    (strict:∀ t>0,F t<F 0+t):
    74843805256154231*M.RB univ<75324575759831440*M.HB univ:=by
  have witness:∃ a∈multiCert50,0<a.2 ∧ dot (mixedCoeff multiP50 multiQ50 a.1)
    (value B (F B) (F 0) (fun i=>deficit F B (c i)) (fun i=>surplus F B (c i))
      (fun i=>subsetAvg univ (i.val+1) (subsetG M)))<0:=by
    refine ⟨(.inl (.inl (.deficit 0)), (160368824055707367/188311439399578600:ℚ)), ?_,by decide +kernel,?_⟩
    · simp [multiCert50]
    · simpa only [Prod.fst] using mixed_deficit_strict multiP50 multiQ50 M hF muB strict 0 (act 0)
  have H:=mixed_sorted_strict (by decide : 0<50) (480770503677209/75324575759831440:ℚ) multiP50 multiQ50 multiCert50 multiCert50_valid multiCert50_eq M hF muB.le bounds act sorted (cuts50 M hF muB.le act sorted) witness
  norm_num at H
  linarith only [H]

#print axioms strong_active_50_sorted
#print axioms strong_active_50_sorted_strict
end
end StrongAverage
end HeterogeneousSure
end OrderValue
