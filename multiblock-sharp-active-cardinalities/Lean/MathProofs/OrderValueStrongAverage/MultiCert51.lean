import MathProofs.OrderValueStrongAverage.MixedDeficitStrict
import MathProofs.OrderValueStrongAverage.Multi51Cut0
import MathProofs.OrderValueStrongAverage.Multi51Cut1
import MathProofs.OrderValueStrongAverage.Multi51Cut2
import MathProofs.OrderValueStrongAverage.Multi51Cut3
import MathProofs.OrderValueStrongAverage.Multi51Cut4
import MathProofs.OrderValueStrongAverage.Multi51Cut5
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def multiP51:Fin 6→Fin 51→ℚ:=![(fun i=>Multi51Cut0.p (Multi51Cut0.rankBlock i)), (fun i=>Multi51Cut1.p (Multi51Cut1.rankBlock i)), (fun i=>Multi51Cut2.p (Multi51Cut2.rankBlock i)), (fun i=>Multi51Cut3.p (Multi51Cut3.rankBlock i)), (fun i=>Multi51Cut4.p (Multi51Cut4.rankBlock i)), (fun i=>Multi51Cut5.p (Multi51Cut5.rankBlock i))]
def multiQ51:Fin 6→Fin 51→ℚ:=![Multi51Cut0.q, Multi51Cut1.q, Multi51Cut2.q, Multi51Cut3.q, Multi51Cut4.q, Multi51Cut5.q]
def multiCert51:List (MixedRow 51 6×ℚ):=[
  (.inl (.inl (.deficit 0)), (631872871472395627118/740849010580714273875:ℚ)),
  (.inl (.inl (.orderedY 0 1)), (1284388006644606555136/740849010580714273875:ℚ)),
  (.inl (.inl (.deficit 1)), (631872871472395627118/740849010580714273875:ℚ)),
  (.inl (.inl (.orderedY 1 2)), (10372356043442305011/4842150395952380875:ℚ)),
  (.inl (.inl (.deficit 2)), (631872871472395627118/740849010580714273875:ℚ)),
  (.inl (.inl (.orderedY 2 3)), (73504766339657577094/35278524313367346375:ℚ)),
  (.inl (.inl (.deficit 3)), (631872871472395627118/740849010580714273875:ℚ)),
  (.inl (.inl (.orderedY 3 4)), (454445369134932122911/246949670193571424625:ℚ)),
  (.inl (.inl (.strong 4)), (315936435736197813559/740849010580714273875:ℚ)),
  (.inl (.inl (.orderedY 4 5)), (75564220000609886374/49389934038714284925:ℚ)),
  (.inl (.inl (.deficit 5)), (631872871472395627118/740849010580714273875:ℚ)),
  (.inl (.inl (.orderedY 5 6)), (170616874465917612029/141114097253469385500:ℚ)),
  (.inl (.inl (.strong 6)), (315936435736197813559/740849010580714273875:ℚ)),
  (.inl (.inl (.orderedY 6 7)), (287914119676312687007/317506718820306117375:ℚ)),
  (.inl (.inl (.strong 7)), (158550746241339408577/1481698021161428547750:ℚ)),
  (.inl (.inl (.orderedX 7 8)), (20579222836132879067/32210826546987577125:ℚ)),
  (.inl (.inl (.deficit 8)), (35933505894369819799605355760945990756363/73713776839905045841948497242504047239000:ℚ)),
  (.inl (.inl (.strong 8)), (43522780169903178275280468449823390211069/147427553679810091683896994485008094478000:ℚ)),
  (.inl (.inl (.orderedX 8 9)), (374772172794879845382/905482124043095223625:ℚ)),
  (.inl (.inl (.strong 9)), (16796983993842531730357/32597356465551428050500:ℚ)),
  (.inl (.inl (.orderedX 9 10)), (769254403368233623/3256479167387755050:ℚ)),
  (.inl (.inl (.strong 10)), (484648195693297903963/987798680774285698500:ℚ)),
  (.inl (.inl (.orderedX 10 11)), (26635318232907306802/246949670193571424625:ℚ)),
  (.inl (.inl (.strong 11)), (49292423326532688469/105835572940102039125:ℚ)),
  (.inl (.inl (.orderedX 11 12)), (7228299866553302986/246949670193571424625:ℚ)),
  (.inl (.inl (.strong 12)), (1092905971692400562/2477755888229813625:ℚ)),
  (.inl (.inl (.strong 13)), (48433016751229068607/113976770858571426750:ℚ)),
  (.inl (.inl (.strong 14)), (2191889095981853/5169014551409135:ℚ)),
  (.inl (.inl (.strong 15)), (16671704216795230063818195668/39379165140148522276550522175:ℚ)),
  (.inl (.inl (.old 16)), (511200614295981941775067508/10580664573009602955113574645:ℚ)),
  (.inl (.inl (.strong 16)), (426759270216521700687404016647/1218006735730175223902609174250:ℚ)),
  (.inl (.inl (.pair 17)), (420999731916084062671771980286/4073555860608697137718726238325:ℚ)),
  (.inl (.inl (.strong 17)), (117134216390759127690208264513307/366620027454782742394685361449250:ℚ)),
  (.inl (.inl (.pair 18)), (276615398710192791555137816268436/1804156450895904548100162173447625:ℚ)),
  (.inl (.inl (.strong 18)), (108059291241124710957541701017551/400923655754645455133369371877250:ℚ)),
  (.inl (.inl (.pair 19)), (14889869300092750995126339520783/74913070625435482966096699243500:ℚ)),
  (.inl (.inl (.strong 19)), (285377310812720167810434913450747/1273522200632403210423643887139500:ℚ)),
  (.inl (.inl (.mean 20)), (1059154077719786123378210334337079333/4410389312532959803869996444576537000:ℚ)),
  (.inl (.inl (.strong 20)), (2670686026697467102812092367703198963/8820778625065919607739992889153074000:ℚ)),
  (.inl (.inl (.deficit 21)), (61533749696651263915262056130184917/5145454197955119771181662518672626500:ℚ)),
  (.inl (.inl (.old 21)), (857989274424695499994684885916694619/3087272518773071862708997511203575900:ℚ)),
  (.inl (.inl (.mean 22)), (12302531303517839344977234620978447/268643751446031998135328495888930000:ℚ)),
  (.inl (.inl (.old 22)), (14827264909347173948894944486394236517/55609256549328623614012998649008510000:ℚ)),
  (.inl (.inl (.mean 23)), (5615117892682251068831352679592552369/60243361261772675581847415203092552500:ℚ)),
  (.inl (.inl (.old 23)), (15110778569169979912729453921647711017/60243361261772675581847415203092552500:ℚ)),
  (.inl (.inl (.mean 24)), (339115117249143977109949232132232757/2480608993131816053370187684833222750:ℚ)),
  (.inl (.inl (.old 24)), (23449616099528694865917382874452567/99224359725272642134807507393328910:ℚ)),
  (.inl (.inl (.mean 25)), (573877722359495664682037775148729/3247933215229873719633633629896200:ℚ)),
  (.inl (.inl (.old 25)), (170208945052485259297727856097059847/763264305579020324113903903025607000:ℚ)),
  (.inl (.inl (.mean 26)), (81482520913820208615601125422369831/381632152789510162056951951512803500:ℚ)),
  (.inl (.inl (.old 26)), (80420509680716140310376699101065199/381632152789510162056951951512803500:ℚ)),
  (.inl (.inl (.mean 27)), (20851775376726906201566835511846577/84256449317164581233353028256073500:ℚ)),
  (.inl (.inl (.old 27)), (2400162118270559631894733736501191/12036635616737797319050432608010500:ℚ)),
  (.inl (.inl (.mean 28)), (159128689658840922083719130435526707/1769385435660456205900413593377543500:ℚ)),
  (.inl (.inl (.pair 28)), (1337230087409740905814761993110276641/3538770871320912411800827186755087000:ℚ)),
  (.inl (.inl (.mean 29)), (380539518075950800051202798286335909/1235761256651747191422511081089078000:ℚ)),
  (.inl (.inl (.old 29)), (398721871926025714517213268037868429/2224370261973144944560519945960340400:ℚ)),
  (.inl (.inl (.mean 30)), (310385626890310516401655160965025453/926820942488810393566883310816808500:ℚ)),
  (.inl (.inl (.old 30)), (94684270314836945356652704559412403/556092565493286236140129986490085100:ℚ)),
  (.inl (.inl (.mean 31)), (518916534890404925881486851457668901/1441721466093705056659596261270591000:ℚ)),
  (.inl (.inl (.old 31)), (134107423074240193013946381054259669/828222969883617798506576575623531000:ℚ)),
  (.inl (.inl (.mean 32)), (621557030631079514179221277367115451/1621936649355418188742045793929414875:ℚ)),
  (.inl (.inl (.old 32)), (250035060560595720464795473072179206/1621936649355418188742045793929414875:ℚ)),
  (.inl (.inl (.mean 33)), (154530054209434592690550878731971803/381632152789510162056951951512803500:ℚ)),
  (.inl (.inl (.old 33)), (149523551774696921649938083549861/1017685740772027098818538537367476:ℚ)),
  (.inl (.inl (.mean 34)), (11589779822501316529836320694165727/27259439484965011575496567965200250:ℚ)),
  (.inl (.inl (.old 34)), (1132184355844445842180054553843/8076870958508151577924909026726:ℚ)),
  (.inl (.inl (.mean 35)), (19119546439400323350694964090907701693/61633592675505891172197740169317765250:ℚ)),
  (.inl (.inl (.pair 35)), (11001205876162870107034042793090371643/41089061783670594114798493446211843500:ℚ)),
  (.inl (.inl (.mean 36)), (109638256069422196135720793245458607/328443002574944285812080599385583500:ℚ)),
  (.inl (.inl (.pair 36)), (765898426146033035033186418282032389/2992480690127270159621178794401983000:ℚ)),
  (.inl (.inl (.mean 37)), (918934895225819605523792422022434277/2581858339790257524936317794418252250:ℚ)),
  (.inl (.inl (.pair 37)), (8851691813476920003439367379203665687/36146016757063605349108449121855531500:ℚ)),
  (.inl (.inl (.mean 38)), (666450775674115926269274724203527407/1769385435660456205900413593377543500:ℚ)),
  (.inl (.inl (.pair 38)), (829908001394465901629206399342275941/3538770871320912411800827186755087000:ℚ)),
  (.inl (.inl (.mean 39)), (6042308935283607033084842010628273/15253322721210829361210462011875375:ℚ)),
  (.inl (.inl (.pair 39)), (685733569461796044879861595097348/3050664544242165872242092402375075:ℚ)),
  (.inl (.inl (.mean 40)), (86713254081657465901679528183826269477/209229827766848946347723907416894518875:ℚ)),
  (.inl (.inl (.pair 40)), (45115585653351167623657932337732488212/209229827766848946347723907416894518875:ℚ)),
  (.inl (.inl (.mean 41)), (72284222707640442266841444645346027/167450842550499356820907488929087250:ℚ)),
  (.inl (.inl (.pair 41)), (161765245779949707818070976237033399/781437265235663665164234948335740500:ℚ)),
  (.inl (.inl (.mean 42)), (42734571004653950786332478743672198/95408038197377540514237987878200875:ℚ)),
  (.inl (.inl (.pair 42)), (37951441484338206600350326937719159/190816076394755081028475975756401750:ℚ)),
  (.inl (.inl (.mean 43)), (145215652029712498268619827735239073/313483554077097633118210531599802875:ℚ)),
  (.inl (.inl (.pair 43)), (2397910637253806091466759247215222/12539342163083905324728421263992115:ℚ)),
  (.inl (.inl (.mean 44)), (478600945973564054024149111007807238053/1001893438830404035445800858992969988500:ℚ)),
  (.inl (.inl (.pair 44)), (244979666276780932796510289793361671/1331419852266317655077476224575375400:ℚ)),
  (.inl (.inl (.mean 45)), (172218287214067322123449083230006381/350487459860711056877591504895091950:ℚ)),
  (.inl (.inl (.pair 45)), (1862803207561730426904095595648641819/10514623795821331706327745146852758500:ℚ)),
  (.inl (.inl (.mean 46)), (338460600882520769677479598783413623/671146199733276491893260328522516500:ℚ)),
  (.inl (.inl (.pair 46)), (229123762833148199525392551527063509/1342292399466552983786520657045033000:ℚ)),
  (.inl (.inl (.mean 47)), (27958160920187608311282503327031331/54124693526877136443004865203428750:ℚ)),
  (.inl (.inl (.pair 47)), (17814771637527631140562024923813599/108249387053754272886009730406857500:ℚ)),
  (.inl (.inl (.mean 48)), (2041894813713221982123128302861861/3866049537634081174500347514530625:ℚ)),
  (.inl (.inl (.pair 48)), (613800184490361846504311857527817/3866049537634081174500347514530625:ℚ)),
  (.inl (.inl (.mean 49)), (3448857090472440015597840778585619/6396554689540025215991484069496125:ℚ)),
  (.inl (.inl (.pair 49)), (39213426054241765665130251203012/255862187581601008639659362779845:ℚ)),
  (.inl (.inl (.mean 50)), (12500385643526725011830133796924/17917520138767577635830487589625:ℚ)),
  (.inl (.inl (.strong 50)), (2652354953628816441543404967043/35835040277535155271660975179250:ℚ)),
  (.inr 0, (14936638929235520821363/181985415466794653883015:ℚ)),
  (.inr 1, (295539275886807752842463/2986701818543276966668305:ℚ)),
  (.inr 2, (6250020462691951756318234/130795517887634843383635495:ℚ)),
  (.inr 3, (8343087123431244860948527102/28382627381616761014248902415:ℚ)),
  (.inr 4, (673195521133856693200894814/3153625264624084557138766935:ℚ)),
  (.inr 5, (1488070611167127260045467/5641547879470634270373465:ℚ))]

theorem multiCert51_valid:mixedCertValid multiCert51:=by
  unfold multiCert51
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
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

theorem multiCert51_eq:∀ k,mixedVector multiP51 multiQ51 multiCert51 k=target (372029045611571/59291637501457725:ℚ) k:=by
  intro k
  rw [←targetFast_eq]
  rcases k with k|⟨k|⟨k|k⟩⟩ <;> fin_cases k <;> decide +kernel

theorem cuts51 {F:ℝ→ℝ}{c:Fin 51→NNReal}{B:ℝ}
    (M:Recurrences F c B univ)(hF:StageShape F)(muB:F 0≤B)
    (act:∀ i:Fin 51,B≤F (c i))(sort:Antitone c):
    ∀ j,(∑ r∈range 51,subsetAvg univ (r+1) (subsetG M))≤
      (∑ i:Fin 51,(multiP51 j i:ℝ)*deficit F B (c i))+
      (∑ i:Fin 51,(multiQ51 j i:ℝ)*surplus F B (c i)):=by
  intro j
  fin_cases j
  · exact Multi51Cut0.cut_bound M hF muB act sort
  · exact Multi51Cut1.cut_bound M hF muB act sort
  · exact Multi51Cut2.cut_bound M hF muB act sort
  · exact Multi51Cut3.cut_bound M hF muB act sort
  · exact Multi51Cut4.cut_bound M hF muB act sort
  · exact Multi51Cut5.cut_bound M hF muB act sort

theorem strong_active_51_sorted {F:ℝ→ℝ}{c:Fin 51→NNReal}{B:ℝ}
    (M:Recurrences F c B univ)(hF:StageShape F)(muB:F 0≤B)
    (bounds:∀ i∈(univ:Finset (Fin 51)),(c i:ℝ)≤B)
    (act:∀ i:Fin 51,B≤F (c i))(sorted:Antitone c):
    58919608455846154*M.RB univ≤59291637501457725*M.HB univ:=by
  have H:=mixed_sorted_bound (by decide : 0<51) (372029045611571/59291637501457725:ℚ) multiP51 multiQ51 multiCert51 multiCert51_valid multiCert51_eq M hF muB bounds act sorted (cuts51 M hF muB act sorted)
  norm_num at H
  linarith only [H]

theorem strong_active_51_sorted_strict {F:ℝ→ℝ}{c:Fin 51→NNReal}{B:ℝ}
    (M:Recurrences F c B univ)(hF:StageShape F)(muB:F 0<B)
    (bounds:∀ i∈(univ:Finset (Fin 51)),(c i:ℝ)≤B)
    (act:∀ i:Fin 51,B≤F (c i))(sorted:Antitone c)
    (strict:∀ t>0,F t<F 0+t):
    58919608455846154*M.RB univ<59291637501457725*M.HB univ:=by
  have witness:∃ a∈multiCert51,0<a.2 ∧ dot (mixedCoeff multiP51 multiQ51 a.1)
    (value B (F B) (F 0) (fun i=>deficit F B (c i)) (fun i=>surplus F B (c i))
      (fun i=>subsetAvg univ (i.val+1) (subsetG M)))<0:=by
    refine ⟨(.inl (.inl (.deficit 0)), (631872871472395627118/740849010580714273875:ℚ)), ?_,by decide +kernel,?_⟩
    · simp [multiCert51]
    · simpa only [Prod.fst] using mixed_deficit_strict multiP51 multiQ51 M hF muB strict 0 (act 0)
  have H:=mixed_sorted_strict (by decide : 0<51) (372029045611571/59291637501457725:ℚ) multiP51 multiQ51 multiCert51 multiCert51_valid multiCert51_eq M hF muB.le bounds act sorted (cuts51 M hF muB.le act sorted) witness
  norm_num at H
  linarith only [H]

#print axioms strong_active_51_sorted
#print axioms strong_active_51_sorted_strict
end
end StrongAverage
end HeterogeneousSure
end OrderValue
