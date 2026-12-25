import MathProofs.OrderValueStrongAverage.MixedDeficitStrict
import MathProofs.OrderValueStrongAverage.Multi54Cut0
import MathProofs.OrderValueStrongAverage.Multi54Cut1
import MathProofs.OrderValueStrongAverage.Multi54Cut2
import MathProofs.OrderValueStrongAverage.Multi54Cut3
import MathProofs.OrderValueStrongAverage.Multi54Cut4
import MathProofs.OrderValueStrongAverage.Multi54Cut5
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def multiP54:Fin 6→Fin 54→ℚ:=![(fun i=>Multi54Cut0.p (Multi54Cut0.rankBlock i)), (fun i=>Multi54Cut1.p (Multi54Cut1.rankBlock i)), (fun i=>Multi54Cut2.p (Multi54Cut2.rankBlock i)), (fun i=>Multi54Cut3.p (Multi54Cut3.rankBlock i)), (fun i=>Multi54Cut4.p (Multi54Cut4.rankBlock i)), (fun i=>Multi54Cut5.p (Multi54Cut5.rankBlock i))]
def multiQ54:Fin 6→Fin 54→ℚ:=![Multi54Cut0.q, Multi54Cut1.q, Multi54Cut2.q, Multi54Cut3.q, Multi54Cut4.q, Multi54Cut5.q]
def multiCert54:List (MixedRow 54 6×ℚ):=[
  (.inl (.inl (.deficit 0)), (4218709749475541063663/4919809367136286546560:ℚ)),
  (.inl (.inl (.orderedY 0 1)), (503849096985153581984237/265915696293716287841568:ℚ)),
  (.inl (.inl (.deficit 1)), (4218709749475541063663/4919809367136286546560:ℚ)),
  (.inl (.inl (.orderedY 1 2)), (455087405054737901483741/192050225101017318996688:ℚ)),
  (.inl (.inl (.deficit 2)), (4218709749475541063663/4919809367136286546560:ℚ)),
  (.inl (.inl (.orderedY 2 3)), (7924563297325936141807729/3389121619429717394059200:ℚ)),
  (.inl (.inl (.deficit 3)), (4218709749475541063663/4919809367136286546560:ℚ)),
  (.inl (.inl (.orderedY 3 4)), (6053760386544813304779817/2880753376515259784950320:ℚ)),
  (.inl (.inl (.deficit 4)), (98917894743450259621948416741072493/187568562575412903240768768983827200:ℚ)),
  (.inl (.inl (.orderedX 4 5)), (61921126564524603135152102107725317/187568562575412903240768768983827200:ℚ)),
  (.inl (.inl (.orderedY 4 5)), (3548088202777285496277491289585997519/2438391313480367742129993996789753600:ℚ)),
  (.inl (.inl (.orderedX 5 6)), (222760147872499465892252620956523127/187568562575412903240768768983827200:ℚ)),
  (.inl (.inl (.orderedY 5 6)), (639893606936702264973594033876490549/2438391313480367742129993996789753600:ℚ)),
  (.inl (.inl (.strong 6)), (2237582113876131060511592247998003081/4876782626960735484259987993579507200:ℚ)),
  (.inl (.inl (.orderedX 6 7)), (477250671358710005827451/423294373692038172482496:ℚ)),
  (.inl (.inl (.strong 7)), (30588459495121180741893677/53183139258743257568313600:ℚ)),
  (.inl (.inl (.orderedX 7 8)), (54099821634988133991140227/64816950971593345161382200:ℚ)),
  (.inl (.inl (.strong 8)), (11725693839871152893666867/21105982185014669284742400:ℚ)),
  (.inl (.inl (.orderedX 8 9)), (2166080295720542081062111/3728033781372689133465120:ℚ)),
  (.inl (.inl (.strong 9)), (5103459219954568919641211/9566275363522372116061440:ℚ)),
  (.inl (.inl (.orderedX 9 10)), (3211036063152178301794723/8642260129545779354850960:ℚ)),
  (.inl (.inl (.strong 10)), (4150330714006315372919149/8133891886631321745742080:ℚ)),
  (.inl (.inl (.orderedX 10 11)), (1441819447648984364238839/6913808103636623483880768:ℚ)),
  (.inl (.inl (.strong 11)), (67297690231418444291004169/138276162072732469677615360:ℚ)),
  (.inl (.inl (.orderedX 11 12)), (2542076331131419809143/27435746443002474142384:ℚ)),
  (.inl (.inl (.strong 12)), (106778268561844303255802933/230460270121220782796025600:ℚ)),
  (.inl (.inl (.orderedX 12 13)), (19526434215437193908831/830986550917863399504900:ℚ)),
  (.inl (.inl (.strong 13)), (23426972090809289654181107/53183139258743257568313600:ℚ)),
  (.inl (.inl (.strong 14)), (3415289338398145838191763/7977470888811488635247040:ℚ)),
  (.inl (.inl (.strong 15)), (10595783586385707021547/24774754313079157252320:ℚ)),
  (.inl (.inl (.strong 16)), (970753195947875888247787/2279277396803282467213440:ℚ)),
  (.inl (.inl (.old 17)), (86503954711836450802768579/2951664228860250795041404800:ℚ)),
  (.inl (.inl (.strong 17)), (2246387234586033957853220003/5903328457720501590082809600:ℚ)),
  (.inl (.inl (.pair 18)), (81491827894403626057380193/948749216419366326977594400:ℚ)),
  (.inl (.inl (.strong 18)), (4497387381601821683285110213/13282489029871128577686321600:ℚ)),
  (.inl (.inl (.old 19)), (80161686884499979985260181627/584429517314329657418198150400:ℚ)),
  (.inl (.inl (.strong 19)), (85227653631121878492000517213/389619678209553104945465433600:ℚ)),
  (.inl (.inl (.deficit 20)), (7562992590894509497304407095377/25390215696655877338946164089600:ℚ)),
  (.inl (.inl (.old 20)), (4664250485436068685855079106701/25390215696655877338946164089600:ℚ)),
  (.inl (.inl (.deficit 21)), (30368473073468370311272949650939/177731509876591141372623148627200:ℚ)),
  (.inl (.inl (.old 21)), (120521735256950638572814561257421/533194529629773424117869445881600:ℚ)),
  (.inl (.inl (.mean 22)), (3556317713026801055620304220943/13439055567228063619858083072000:ℚ)),
  (.inl (.inl (.strong 22)), (180622446218503591171319978411111/618196556092490926513471821312000:ℚ)),
  (.inl (.inl (.mean 23)), (12616352262494363530095797577361223/498266424210547686769858287977472000:ℚ)),
  (.inl (.inl (.old 23)), (9544210850463141892470939695744939/34762773782131233960687787533312000:ℚ)),
  (.inl (.inl (.mean 24)), (3148256204377103029999797859063991/42708550646618373151702138969497600:ℚ)),
  (.inl (.inl (.old 24)), (33110379695543708247687019669026889/128125651939855119455106416908492800:ℚ)),
  (.inl (.inl (.mean 25)), (1118818662384185254279488020061029/23818230168306400411526192886835200:ℚ)),
  (.inl (.inl (.old 25)), (696326698030460059862871962734891/2858187620196768049383143146420224:ℚ)),
  (.inl (.inl (.orderedX 25 26)), (23530225217448668805729374924173/330808752337588894604530456761600:ℚ)),
  (.inl (.inl (.pair 26)), (913139106019095627453179878229759/1984852514025533367627182740569600:ℚ)),
  (.inl (.inl (.mean 27)), (905697143567858926370827740751951/4609980032575432337714747010355200:ℚ)),
  (.inl (.inl (.old 27)), (3008076210393816732635069436597809/13829940097726297013144241031065600:ℚ)),
  (.inl (.inl (.mean 28)), (273247561212328702173578404673911789/1182250333808663147699391028746547200:ℚ)),
  (.inl (.inl (.old 28)), (730457405290024664558752135080967571/3546751001425989443098173086239641600:ℚ)),
  (.inl (.inl (.mean 29)), (86423578945741659879420123551384191/328402870502406429916497507985152000:ℚ)),
  (.inl (.inl (.old 29)), (21375928465977882443407965894132601/109467623500802143305499169328384000:ℚ)),
  (.inl (.inl (.mean 30)), (209241393715931146311444615626469059/714546905049192012345785786605056000:ℚ)),
  (.inl (.inl (.old 30)), (30568728934471429294959188220211057/164895439626736618233642873831936000:ℚ)),
  (.inl (.inl (.mean 31)), (457811085265126287239186379385970891/1429093810098384024691571573210112000:ℚ)),
  (.inl (.inl (.old 31)), (58112204189461012850203211199419593/329790879253473236467285747663872000:ℚ)),
  (.inl (.inl (.mean 32)), (10985618848808202076999085602917983/31757640224408533882034923849113600:ℚ)),
  (.inl (.inl (.old 32)), (2282275846132540828021807215387671/13610417239032228806586395935334400:ℚ)),
  (.inl (.inl (.mean 33)), (1886999575007196279033538251454963/5103906464637085802469898475750400:ℚ)),
  (.inl (.inl (.old 33)), (744467237745765756698301537577213/4660088511190382689211646434380800:ℚ)),
  (.inl (.inl (.mean 34)), (732837387530410250233874903173/3059406848207971828526553594000:ℚ)),
  (.inl (.inl (.pair 34)), (46183044810395629616299229048063/151558308480456450582392347272000:ℚ)),
  (.inl (.inl (.mean 35)), (363886554607447006101482482830511/1362153686095954271901007763136000:ℚ)),
  (.inl (.inl (.pair 35)), (2377657402393686833020224477508867/8172922116575725631406046578816000:ℚ)),
  (.inl (.inl (.mean 36)), (18268915727419868295920073914220857/62362949193871297752685268460096000:ℚ)),
  (.inl (.inl (.pair 36)), (797545228511168805008798145999060689/2868695662918079696623522349164416000:ℚ)),
  (.inl (.inl (.mean 37)), (773212797392946856003908082972259881/2438391313480367742129993996789753600:ℚ)),
  (.inl (.inl (.pair 37)), (56388204174702476647022767620529513/212034027259162412359129912764326400:ℚ)),
  (.inl (.inl (.mean 38)), (55295295614185939474868217553396673/162757906150093736145428984726707200:ℚ)),
  (.inl (.inl (.pair 38)), (82882646965960998375034430013590687/325515812300187472290857969453414400:ℚ)),
  (.inl (.inl (.mean 39)), (1442130817062073199862457982417887631/3994966787320482614478711443291904000:ℚ)),
  (.inl (.inl (.pair 39)), (1949509591723351638271516094226347569/7989933574640965228957422886583808000:ℚ)),
  (.inl (.inl (.mean 40)), (228018366498767338918603316641066907/598549030852894607744197184883456000:ℚ)),
  (.inl (.inl (.pair 40)), (1960957716893342482198091059017461251/8379686431940524508418760588368384000:ℚ)),
  (.inl (.inl (.mean 41)), (6652766748764908692056502664952555939/16642988330104097287553927279676096000:ℚ)),
  (.inl (.inl (.pair 41)), (7476770428485482452717079040525358861/33285976660208194575107854559352192000:ℚ)),
  (.inl (.inl (.mean 42)), (44253974563542200885811311411790187/106017013629581206179564956382163200:ℚ)),
  (.inl (.inl (.pair 42)), (1052300078449633198511771575773264379/4876782626960735484259987993579507200:ℚ)),
  (.inl (.inl (.mean 43)), (7490998483321829021693446194366991811/17256307756937987098150726746512102400:ℚ)),
  (.inl (.inl (.pair 43)), (7159233623895213388880378414747497309/34512615513875974196301453493024204800:ℚ)),
  (.inl (.inl (.mean 44)), (900851441341693456526926848831263989/2002583863150828132377985573052021760:ℚ)),
  (.inl (.inl (.pair 44)), (2397896854043075136322699132234956097/12015503178904968794267913438312130560:ℚ)),
  (.inl (.inl (.mean 45)), (130058127785301980946622871496417659/279864204477600204835432766420313600:ℚ)),
  (.inl (.inl (.pair 45)), (107540529578121412185526802978524021/559728408955200409670865532840627200:ℚ)),
  (.inl (.inl (.mean 46)), (1376325968419536749001502132168493/2874613985830082808287643969100800:ℚ)),
  (.inl (.inl (.pair 46)), (28761057844026470126728560538231/155384539774599070718251025356800:ℚ)),
  (.inl (.inl (.mean 47)), (1571788116218068261529915750627053/3194015539811203120319604410112000:ℚ)),
  (.inl (.inl (.pair 47)), (92421243608311234983201324010693/517948465915330235727503417856000:ℚ)),
  (.inl (.inl (.mean 48)), (200583259939778125770935128563407/397412071773744167044374742272000:ℚ)),
  (.inl (.inl (.pair 48)), (3697594451678120689802072893789/21481733609391576596993229312000:ℚ)),
  (.inl (.inl (.mean 49)), (233573996756835469768702901215721/452056231642633990012976269334400:ℚ)),
  (.inl (.inl (.pair 49)), (150211967909665052827780550442499/904112463285267980025952538668800:ℚ)),
  (.inl (.inl (.mean 50)), (1711530020711778532367080624063/3241204041810011021467497602100:ℚ)),
  (.inl (.inl (.pair 50)), (8321456941799849335883293251961/51859264668960176343479961633600:ℚ)),
  (.inl (.inl (.mean 51)), (3540448365316835521807330333229/6570404573442918269762167084800:ℚ)),
  (.inl (.inl (.pair 51)), (2037683028437319886834825964011/13140809146885836539524334169600:ℚ)),
  (.inl (.inl (.mean 52)), (35657430715109298551888814619/64936613034925517490910905600:ℚ)),
  (.inl (.inl (.pair 52)), (19472349456764654273864751661/129873226069851034981821811200:ℚ)),
  (.inl (.inl (.mean 53)), (1512152173088554095777452089/2705692209788563228787954400:ℚ)),
  (.inl (.inl (.pair 53)), (90567923162253146764878443/624390509951206898951066400:ℚ)),
  (.inr 0, (607501472684219523/1683068923411117646:ℚ)),
  (.inr 1, (113274910401534451187/2073540913642496939872:ℚ)),
  (.inr 2, (1405532795116946148857923/12130214344808607098251200:ℚ)),
  (.inr 3, (332123108255337678299/3432067719132408728064:ℚ)),
  (.inr 4, (144819493394046540543107/5579898598611959265195552:ℚ)),
  (.inr 5, (257291254963405587159721931/743986479814927902026073600:ℚ))]

theorem multiCert54_valid:mixedCertValid multiCert54:=by
  unfold multiCert54
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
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

theorem multiCert54_eq:∀ k,mixedVector multiP54 multiQ54 multiCert54 k=target (1070285876438674156537/179232393335225439108900:ℚ) k:=by
  intro k
  rw [←targetFast_eq]
  rcases k with k|⟨k|⟨k|k⟩⟩ <;> fin_cases k <;> decide +kernel

theorem cuts54 {F:ℝ→ℝ}{c:Fin 54→NNReal}{B:ℝ}
    (M:Recurrences F c B univ)(hF:StageShape F)(muB:F 0≤B)
    (act:∀ i:Fin 54,B≤F (c i))(sort:Antitone c):
    ∀ j,(∑ r∈range 54,subsetAvg univ (r+1) (subsetG M))≤
      (∑ i:Fin 54,(multiP54 j i:ℝ)*deficit F B (c i))+
      (∑ i:Fin 54,(multiQ54 j i:ℝ)*surplus F B (c i)):=by
  intro j
  fin_cases j
  · exact Multi54Cut0.cut_bound M hF muB act sort
  · exact Multi54Cut1.cut_bound M hF muB act sort
  · exact Multi54Cut2.cut_bound M hF muB act sort
  · exact Multi54Cut3.cut_bound M hF muB act sort
  · exact Multi54Cut4.cut_bound M hF muB act sort
  · exact Multi54Cut5.cut_bound M hF muB act sort

theorem strong_active_54_sorted {F:ℝ→ℝ}{c:Fin 54→NNReal}{B:ℝ}
    (M:Recurrences F c B univ)(hF:StageShape F)(muB:F 0≤B)
    (bounds:∀ i∈(univ:Finset (Fin 54)),(c i:ℝ)≤B)
    (act:∀ i:Fin 54,B≤F (c i))(sorted:Antitone c):
    178162107458786764952363*M.RB univ≤179232393335225439108900*M.HB univ:=by
  have H:=mixed_sorted_bound (by decide : 0<54) (1070285876438674156537/179232393335225439108900:ℚ) multiP54 multiQ54 multiCert54 multiCert54_valid multiCert54_eq M hF muB bounds act sorted (cuts54 M hF muB act sorted)
  norm_num at H
  linarith only [H]

theorem strong_active_54_sorted_strict {F:ℝ→ℝ}{c:Fin 54→NNReal}{B:ℝ}
    (M:Recurrences F c B univ)(hF:StageShape F)(muB:F 0<B)
    (bounds:∀ i∈(univ:Finset (Fin 54)),(c i:ℝ)≤B)
    (act:∀ i:Fin 54,B≤F (c i))(sorted:Antitone c)
    (strict:∀ t>0,F t<F 0+t):
    178162107458786764952363*M.RB univ<179232393335225439108900*M.HB univ:=by
  have witness:∃ a∈multiCert54,0<a.2 ∧ dot (mixedCoeff multiP54 multiQ54 a.1)
    (value B (F B) (F 0) (fun i=>deficit F B (c i)) (fun i=>surplus F B (c i))
      (fun i=>subsetAvg univ (i.val+1) (subsetG M)))<0:=by
    refine ⟨(.inl (.inl (.deficit 0)), (4218709749475541063663/4919809367136286546560:ℚ)), ?_,by decide +kernel,?_⟩
    · simp [multiCert54]
    · simpa only [Prod.fst] using mixed_deficit_strict multiP54 multiQ54 M hF muB strict 0 (act 0)
  have H:=mixed_sorted_strict (by decide : 0<54) (1070285876438674156537/179232393335225439108900:ℚ) multiP54 multiQ54 multiCert54 multiCert54_valid multiCert54_eq M hF muB.le bounds act sorted (cuts54 M hF muB.le act sorted) witness
  norm_num at H
  linarith only [H]

#print axioms strong_active_54_sorted
#print axioms strong_active_54_sorted_strict
end
end StrongAverage
end HeterogeneousSure
end OrderValue
