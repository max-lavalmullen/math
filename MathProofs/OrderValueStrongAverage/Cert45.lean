import MathProofs.OrderValueStrongAverage.ExtendedCertificate
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def cut45_0:CutData 45 := {
  cut := 1,
  threshold := [8, 7],
  height := 2, width := 8,
  entries := [(0:ℚ), (308/45:ℚ), (86/15:ℚ), (14/3:ℚ), (164/45:ℚ), (8/3:ℚ), (26/15:ℚ), (38/45:ℚ), (7/45:ℚ), (4/15:ℚ), (1/3:ℚ), (16/45:ℚ), (1/3:ℚ), (4/15:ℚ), (7/45:ℚ), (0:ℚ)],
  xleft := (38/45:ℚ), xright := (38/45:ℚ),
  ys := [(28/15:ℚ), (287/165:ℚ), (11501/7095:ℚ), (2144/1419:ℚ), (260758/185115:ℚ), (972673/740460:ℚ), (35386523/28877940:ℚ), (471743/412542:ℚ), (2422229/2268981:ℚ), (1508255/1512654:ℚ), (7047283/7563270:ℚ), (2096632/2406495:ℚ), (21577939/26471445:ℚ), (1243205/1629012:ℚ), (831979/1163580:ℚ), (21275/31734:ℚ), (9982/15867:ℚ), (46874/79335:ℚ), (6854/12341:ℚ), (4610764/8823815:ℚ), (4342144/8823815:ℚ), (57047/122980:ℚ), (200633/458380:ℚ), (208453/504218:ℚ), (4434487/11344905:ℚ), (58757969/158828670:ℚ), (389287/1110690:ℚ), (61532/185115:ℚ), (1669/5289:ℚ), (31721/105780:ℚ), (331919/1163580:ℚ), (158023/581790:ℚ), (1370560/5294289:ℚ), (356593/1443897:ℚ), (3745523/15882867:ℚ), (59464/263835:ℚ), (815306/3781635:ℚ), (161/780:ℚ), (1265/6396:ℚ), (1633/8610:ℚ), (6739/37023:ℚ), (3473/19866:ℚ), (7153/42570:ℚ), (16/99:ℚ), (7/45:ℚ)]
}

theorem cut45_0_valid:validCut cut45_0:=by
  refine ⟨by decide,?_,?_,?_,?_⟩
  · unfold checkedFlow
    decide +kernel
  · decide +kernel
  · decide +kernel
  · intro i
    fin_cases i <;> decide +kernel

#print axioms cut45_0_valid

def cut45_1:CutData 45 := {
  cut := 13,
  threshold := [9, 8, 6, 5, 4, 3, 2, 1, 0, 0, 0, 0, 0, 0],
  height := 8, width := 9,
  entries := [(0:ℚ), (86290832/16581015:ℚ), (17725676/5527005:ℚ), (2126104/1105401:ℚ), (129495556/116067105:ℚ), (3423392/5527005:ℚ), (10788/33497:ℚ), (14384/96965:ℚ), (17980/368467:ℚ), (33951229/16581015:ℚ), (2843048/1105401:ℚ), (12978212/5527005:ℚ), (212700176/116067105:ℚ), (9863828/7737807:ℚ), (4394312/5527005:ℚ), (805504/1842335:ℚ), (373984/1842335:ℚ), (0:ℚ), (26/55:ℚ), (416/473:ℚ), (51584/49665:ℚ), (128960/135751:ℚ), (93496/135751:ℚ), (100688/290895:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (13/129:ℚ), (3328/13545:ℚ), (12896/37023:ℚ), (12896/37023:ℚ), (3596/15867:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (52/2709:ℚ), (2080/37023:ℚ), (3224/37023:ℚ), (1240/15867:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (39/12341:ℚ), (624/61705:ℚ), (124/8815:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (26/61705:ℚ), (32/26445:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (1/26445:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ)],
  xleft := (13969382/16581015:ℚ), xright := (27768853/33162030:ℚ),
  ys := [(10705444/5527005:ℚ), (10002007/5527005:ℚ), (9347647/5527005:ℚ), (8739248/5527005:ℚ), (57216998/38689035:ℚ), (214162961/154756140:ℚ), (7819881163/6035489460:ℚ), (523264139/431106390:ℚ), (245258107/215553195:ℚ), (153381793/143702130:ℚ), (28799189/28740426:ℚ), (473537576/502957455:ℚ), (445322329/502957455:ℚ), (136907959/154756140:ℚ), (18168607/22108020:ℚ), (5761036/7536825:ℚ), (5365474/7536825:ℚ), (368699/555345:ℚ), (2907543/4689580:ℚ), (3499372049/6035489460:ℚ), (630202429/1160671050:ℚ), (731708011/1437021300:ℚ), (27485995/57480852:ℚ), (5874613/13063830:ℚ), (638973463/1508872365:ℚ), (6025560907/15088723650:ℚ), (79577287/211031100:ℚ), (5016107/14068740:ℚ), (1017623/3014730:ℚ), (385849/1205892:ℚ), (33568163/110540100:ℚ), (18606107/64481725:ℚ), (138056668/502957455:ℚ), (30340468/116067105:ℚ), (136736123/548680860:ℚ), (1025286887/4311063900:ℚ), (8591507/37816350:ℚ), (17027707/78382980:ℚ), (114077441/548680860:ℚ), (466999/2344790:ℚ), (3358009/17585925:ℚ), (70887307/386890350:ℚ), (11669767/66324060:ℚ), (11215201/66324060:ℚ), (5393177/33162030:ℚ)]
}

theorem cut45_1_valid:validCut cut45_1:=by
  refine ⟨by decide,?_,?_,?_,?_⟩
  · unfold checkedFlow
    decide +kernel
  · decide +kernel
  · decide +kernel
  · intro i
    fin_cases i <;> decide +kernel

#print axioms cut45_1_valid

def cut45_2:CutData 45 := {
  cut := 12,
  threshold := [9, 8, 6, 5, 4, 3, 2, 1, 0, 0, 0, 0, 0],
  height := 8, width := 9,
  entries := [(0:ℚ), (35310517/6531915:ℚ), (7495988/2177305:ℚ), (13949132/6531915:ℚ), (58612196/45723405:ℚ), (11223116/15241135:ℚ), (2585524/6531915:ℚ), (21576/114595:ℚ), (10788/167485:ℚ), (12387092/6531915:ℚ), (5354988/2177305:ℚ), (5055144/2177305:ℚ), (85805024/45723405:ℚ), (4128456/3048227:ℚ), (2675424/3048227:ℚ), (50344/100491:ℚ), (517824/2177305:ℚ), (0:ℚ), (2/5:ℚ), (33/43:ℚ), (1408/1505:ℚ), (10912/12341:ℚ), (8184/12341:ℚ), (39556/114595:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (10/129:ℚ), (176/903:ℚ), (3520/12341:ℚ), (10912/37023:ℚ), (13640/68757:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (4/301:ℚ), (495/12341:ℚ), (792/12341:ℚ), (1364/22919:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (24/12341:ℚ), (396/61705:ℚ), (1056/114595:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (2/8815:ℚ), (77/114595:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (2/114595:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ)],
  xleft := (16498972/19595745:ℚ), xright := (16385698/19595745:ℚ),
  ys := [(2555092/1306383:ℚ), (131385379/71851065:ℚ), (122878699/71851065:ℚ), (114969512/71851065:ℚ), (13697018/9144681:ℚ), (256561687/182893620:ℚ), (144255661/109736172:ℚ), (48310897/39191490:ℚ), (249335971/215553195:ℚ), (156100369/143702130:ℚ), (146714521/143702130:ℚ), (43913872/45723405:ℚ), (864727/899745:ℚ), (43757951/49069020:ℚ), (1139231/1375140:ℚ), (75501859/97978725:ℚ), (70320511/97978725:ℚ), (183629569/274340430:ℚ), (114325711/182893620:ℚ), (3528166991/6035489460:ℚ), (4130045453/7544361825:ℚ), (245910481/479007100:ℚ), (2519273/5225532:ℚ), (65151059/143702130:ℚ), (644203057/1508872365:ℚ), (21240241/52757775:ℚ), (1042908913/2743404300:ℚ), (21912243/60964540:ℚ), (6667771/19595745:ℚ), (5056177/15676596:ℚ), (439858027/1437021300:ℚ), (243792128/838262425:ℚ), (139141537/502957455:ℚ), (3803881/14438970:ℚ), (1515763567/6035489460:ℚ), (1033186601/4311063900:ℚ), (7476727/32659575:ℚ), (17157163/78382980:ℚ), (8841461/42206220:ℚ), (18349609/91446810:ℚ), (43979521/228617025:ℚ), (464180174/2514787275:ℚ), (152823529/862212780:ℚ), (146864059/862212780:ℚ), (3210047/19595745:ℚ)]
}

theorem cut45_2_valid:validCut cut45_2:=by
  refine ⟨by decide,?_,?_,?_,?_⟩
  · unfold checkedFlow
    decide +kernel
  · decide +kernel
  · decide +kernel
  · intro i
    fin_cases i <;> decide +kernel

#print axioms cut45_2_valid

def cut45_3:CutData 45 := {
  cut := 14,
  threshold := [9, 8, 7, 5, 4, 3, 2, 1, 0, 0, 0, 0, 0, 0, 0],
  height := 8, width := 9,
  entries := [(0:ℚ), (86907508/16581015:ℚ), (4641785/1473868:ℚ), (8127859/4421604:ℚ), (34267183/33162030:ℚ), (2030841/3684670:ℚ), (105183/387860:ℚ), (4495/38786:ℚ), (13485/368467:ℚ), (37752239/16581015:ℚ), (31019933/11054010:ℚ), (1860341/736934:ℚ), (32373889/16581015:ℚ), (1497734/1105401:ℚ), (56637/66994:ℚ), (44051/96965:ℚ), (62930/368467:ℚ), (0:ℚ), (2487667/4421604:ℚ), (22711871/22108020:ℚ), (13293761/11054010:ℚ), (2465957/2210802:ℚ), (3845023/4421604:ℚ), (1057224/1842335:ℚ), (572663/1842335:ℚ), (0:ℚ), (0:ℚ), (182/1419:ℚ), (6448/21285:ℚ), (8060/19393:ℚ), (23374/58179:ℚ), (44051/174537:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (52/1935:ℚ), (403/5289:ℚ), (403/3526:ℚ), (6293/63468:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (26/5289:ℚ), (403/26445:ℚ), (217/10578:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (13/17630:ℚ), (217/105780:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (2/26445:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ)],
  xleft := (27768853/33162030:ℚ), xright := (13777547/16581015:ℚ),
  ys := [(2344982/1105401:ℚ), (10964836/5527005:ℚ), (10253839/5527005:ℚ), (9588803/5527005:ℚ), (62767424/38689035:ℚ), (234778829/154756140:ℚ), (778368401/548680860:ℚ), (114371737/86221278:ℚ), (267346537/215553195:ℚ), (166634851/143702130:ℚ), (155776441/143702130:ℚ), (101923069/100591491:ℚ), (476246131/502957455:ℚ), (136907959/154756140:ℚ), (19023643/22108020:ℚ), (66364022/82905075:ℚ), (61813823/82905075:ℚ), (2305997/3316203:ℚ), (33498851/51585380:ℚ), (523582691/862212780:ℚ), (329993924/580335525:ℚ), (766192747/1437021300:ℚ), (143882863/287404260:ℚ), (13528243/28740426:ℚ), (19105223/43110639:ℚ), (6304060219/15088723650:ℚ), (130792097/331620300:ℚ), (57692989/154756140:ℚ), (5850212/16581015:ℚ), (22174543/66324060:ℚ), (35063111/110540100:ℚ), (8326201/27635025:ℚ), (144101707/502957455:ℚ), (4522504/16581015:ℚ), (1568823391/6035489460:ℚ), (1069025699/4311063900:ℚ), (85071148/359255325:ℚ), (195158441/862212780:ℚ), (186717517/862212780:ℚ), (5348781/25792690:ℚ), (1830883/9211675:ℚ), (73762699/386890350:ℚ), (2427881/13264812:ℚ), (11663077/66324060:ℚ), (2803468/16581015:ℚ)]
}

theorem cut45_3_valid:validCut cut45_3:=by
  refine ⟨by decide,?_,?_,?_,?_⟩
  · unfold checkedFlow
    decide +kernel
  · decide +kernel
  · decide +kernel
  · intro i
    fin_cases i <;> decide +kernel

#print axioms cut45_3_valid

def extCert45:List (ExtRow 45×ℚ) := [
  (.inl (.deficit 0), (51840883863/61555850200:ℚ)),
  (.inl (.orderedY 0 1), (86882769411/61555850200:ℚ)),
  (.inl (.deficit 1), (51840883863/61555850200:ℚ)),
  (.inl (.orderedY 1 2), (2605099238/1538896255:ℚ)),
  (.inl (.deficit 2), (51840883863/61555850200:ℚ)),
  (.inl (.orderedY 2 3), (1076995320397/677114352200:ℚ)),
  (.inl (.strong 3), (8799839261021/28438802792400:ℚ)),
  (.inl (.orderedX 3 4), (793851227833/3554850349050:ℚ)),
  (.inl (.orderedY 3 4), (799674083869/710970069810:ℚ)),
  (.inl (.orderedX 4 5), (3030129816737/2843880279240:ℚ)),
  (.inl (.strong 5), (76442521174/136725013425:ℚ)),
  (.inl (.orderedX 5 6), (1870974808641/2369900232700:ℚ)),
  (.inl (.strong 6), (7738539907157/14219401396200:ℚ)),
  (.inl (.orderedX 6 7), (220686091711/406268611320:ℚ)),
  (.inl (.strong 7), (3190419350527/6094029169800:ℚ)),
  (.inl (.orderedX 7 8), (257712522131/761753646225:ℚ)),
  (.inl (.strong 8), (1523741092573/3047014584900:ℚ)),
  (.inl (.orderedX 8 9), (11100841507/61555850200:ℚ)),
  (.inl (.strong 9), (38641336223/81253722264:ℚ)),
  (.inl (.orderedX 9 10), (7250506303/101567152830:ℚ)),
  (.inl (.deficit 10), (275409314450153868749/854700333679444051800:ℚ)),
  (.inl (.strong 10), (495491434908513177559/1709400667358888103600:ℚ)),
  (.inl (.orderedX 10 11), (2143675613/184667550600:ℚ)),
  (.inl (.strong 11), (78833163601/184667550600:ℚ)),
  (.inl (.pair 12), (3469167179/99436373400:ℚ)),
  (.inl (.strong 12), (998460214469/2585345708400:ℚ)),
  (.inl (.pair 13), (94153759957/2187600214800:ℚ)),
  (.inl (.strong 13), (329363866697/875040085920:ℚ)),
  (.inl (.pair 14), (488108522631/5489834824760:ℚ)),
  (.inl (.strong 14), (7248042062659/21959339299040:ℚ)),
  (.inl (.strong 15), (1064417343305/3040523902944:ℚ)),
  (.inl (.orderedX 15 16), (6808579031911/49408513422840:ℚ)),
  (.inl (.deficit 16), (174795727407139/266902851921420:ℚ)),
  (.inl (.orderedX 16 17), (17469886945744063/54448181791969680:ℚ)),
  (.inl (.deficit 17), (44925479768815309/666990226951628580:ℚ)),
  (.inl (.pair 17), (146801544777389/269001906413240:ℚ)),
  (.inl (.deficit 18), (175740390673/565130055490:ℚ)),
  (.inl (.pair 18), (2382508231809/9042080887840:ℚ)),
  (.inl (.deficit 19), (57910331913912551/241603271062973820:ℚ)),
  (.inl (.pair 19), (578169970826568283/1932826168503790560:ℚ)),
  (.inl (.deficit 20), (3865795672590584693/22227500937793591440:ℚ)),
  (.inl (.pair 20), (335451458920464557/1010340951717890520:ℚ)),
  (.inl (.mean 21), (147517229293446293/407097086772776400:ℚ)),
  (.inl (.strong 21), (12100754516562337/50887135846597050:ℚ)),
  (.inl (.mean 22), (6388316917691609/38349725565551400:ℚ)),
  (.inl (.old 22), (51494104139396027/230098353393308400:ℚ)),
  (.inl (.mean 23), (562574209535881/2739266111825100:ℚ)),
  (.inl (.old 23), (6931237158253511/32871193341901200:ℚ)),
  (.inl (.mean 24), (25901584247710063/107379231583543920:ℚ)),
  (.inl (.old 24), (800968111462261/4026721184382897:ℚ)),
  (.inl (.mean 25), (4208565559093699/15339890226220560:ℚ)),
  (.inl (.old 25), (864558203586215/4601967067866168:ℚ)),
  (.inl (.mean 26), (655052729247302429/2147584631670878400:ℚ)),
  (.inl (.old 26), (36920255936984401/207830770806859200:ℚ)),
  (.inl (.mean 27), (6120042526475901/18355424202315200:ℚ)),
  (.inl (.old 27), (9260988783727679/55066272606945600:ℚ)),
  (.inl (.mean 28), (12735016423036351/35399746675893600:ℚ)),
  (.inl (.old 28), (16928401103784839/106199240027680800:ℚ)),
  (.inl (.mean 29), (1360006251685349/3539974667589360:ℚ)),
  (.inl (.old 29), (160633550099677/1061992400276808:ℚ)),
  (.inl (.mean 30), (27435790132099/67428088906464:ℚ)),
  (.inl (.old 30), (145329787690183/1011421333596960:ℚ)),
  (.inl (.mean 31), (200335224794369359/468063317159037600:ℚ)),
  (.inl (.old 31), (17443733965074721/127653631952464800:ℚ)),
  (.inl (.mean 32), (583721420241412927/1303890669228747600:ℚ)),
  (.inl (.old 32), (254440562664917119/1955836003843121400:ℚ)),
  (.inl (.mean 33), (5212532444278073/11185336623285825:ℚ)),
  (.inl (.old 33), (66564536166035737/536896157917719600:ℚ)),
  (.inl (.mean 34), (118123417469727623/244494250374838464:ℚ)),
  (.inl (.old 34), (433759597910920313/3667413755622576960:ℚ)),
  (.inl (.mean 35), (4306103648462741275/8627154263226442944:ℚ)),
  (.inl (.old 35), (14615344794702141013/129407313948396644160:ℚ)),
  (.inl (.mean 36), (197295598179016399/485763190496984400:ℚ)),
  (.inl (.pair 36), (104876204497292743/485763190496984400:ℚ)),
  (.inl (.mean 37), (1444717695068887/3400468276748400:ℚ)),
  (.inl (.pair 37), (5664209233951/27423131264100:ℚ)),
  (.inl (.mean 38), (73714109338329791/166622945560671600:ℚ)),
  (.inl (.pair 38), (132880097441569/671866715970450:ℚ)),
  (.inl (.mean 39), (21117209895079219/46019670678661680:ℚ)),
  (.inl (.pair 39), (70343681007211/371126376440820:ℚ)),
  (.inl (.mean 40), (11754546097508113/24779822673125520:ℚ)),
  (.inl (.pair 40), (139730864939/768604921623:ℚ)),
  (.inl (.mean 41), (4038564909932123/8259940891041840:ℚ)),
  (.inl (.pair 41), (8190054487669/46931482335465:ℚ)),
  (.inl (.mean 42), (296570136131327/589995777931560:ℚ)),
  (.inl (.pair 42), (395640311964719/2359983111726240:ℚ)),
  (.inl (.mean 43), (141507588931/274444390584:ℚ)),
  (.inl (.pair 43), (301664412684241/1871710743782880:ℚ)),
  (.inl (.mean 44), (7840991212811/14854847172880:ℚ)),
  (.inl (.pair 44), (2303355908983/14854847172880:ℚ)),
  (.inr (some cut45_0), (926163061/4346161560:ℚ)),
  (.inr (some cut45_1), (28300726347/43944522440:ℚ)),
  (.inr (some cut45_3), (28256663143/197750350980:ℚ))]

theorem extCert45_valid:extCertValid extCert45:=by
  unfold extCert45
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨cut45_0_valid,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨cut45_1_valid,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨cut45_3_valid,by decide +kernel⟩
  exact ext_valid_nil

theorem extCert45_eq:∀ k,extVector extCert45 k=target (166/23759:ℚ) k:=by
  intro k
  rw [←targetFast_eq]
  rcases k with k|⟨k|⟨k|k⟩⟩ <;> fin_cases k <;> decide +kernel

theorem strong_active_45_sorted {F:ℝ→ℝ}{c:Fin 45→NNReal}{B:ℝ}
    (M:Recurrences F c B univ)(hF:StageShape F)(muB:F 0≤B)
    (bounds:∀ i∈(univ:Finset (Fin 45)),(c i:ℝ)≤B)
    (act:∀ i:Fin 45, B≤F (c i))(sorted:Antitone c):
    23593*M.RB univ≤23759*M.HB univ:=by
  have H:=extended_sorted_bound (by decide : 0<45) (166/23759:ℚ) extCert45 extCert45_valid extCert45_eq M hF muB bounds act sorted
  norm_num at H
  linarith only [H]

#print axioms extCert45_valid
#print axioms extCert45_eq
#print axioms strong_active_45_sorted
end
end StrongAverage
end HeterogeneousSure
end OrderValue
