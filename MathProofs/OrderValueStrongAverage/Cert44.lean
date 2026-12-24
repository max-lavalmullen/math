import MathProofs.OrderValueStrongAverage.ExtendedCertificate
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def cut44_0:CutData 44 := {
  cut := 12,
  threshold := [8, 7, 6, 5, 4, 3, 2, 1, 0, 0, 0, 0, 0],
  height := 8, width := 8,
  entries := [(0:ℚ), (56/11:ℚ), (1488/473:ℚ), (6200/3311:ℚ), (143840/135751:ℚ), (10788/19393:ℚ), (64728/252109:ℚ), (32364/368467:ℚ), (21/11:ℚ), (1152/473:ℚ), (7440/3311:ℚ), (238080/135751:ℚ), (161820/135751:ℚ), (172608/252109:ℚ), (1359288/4790071:ℚ), (0:ℚ), (18/43:ℚ), (240/301:ℚ), (11904/12341:ℚ), (11160/12341:ℚ), (107880/160433:ℚ), (151032/435461:ℚ), (0:ℚ), (0:ℚ), (25/301:ℚ), (2560/12341:ℚ), (3720/12341:ℚ), (49600/160433:ℚ), (89900/435461:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (180/12341:ℚ), (540/12341:ℚ), (11160/160433:ℚ), (27900/435461:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (27/12341:ℚ), (1152/160433:ℚ), (4464/435461:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (6/22919:ℚ), (336/435461:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (9/435461:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ)],
  xleft := (37/44:ℚ), xright := (37/44:ℚ),
  ys := [(21/11:ℚ), (840/473:ℚ), (1563/946:ℚ), (5421/3526:ℚ), (35319/24682:ℚ), (854943/641732:ℚ), (30256865/24385816:ℚ), (4027175/3483688:ℚ), (10322935/9580142:ℚ), (4813518/4790071:ℚ), (17966163/19160284:ℚ), (117422985/134121988:ℚ), (27427299/33530497:ℚ), (7890459/10317076:ℚ), (191769/267976:ℚ), (179585/267976:ℚ), (21040/33497:ℚ), (19738/33497:ℚ), (1686591/3048227:ℚ), (917775/1764763:ℚ), (1726983/3529526:ℚ), (464715/1008436:ℚ), (876267/2016872:ℚ), (19233/46904:ℚ), (195343/504218:ℚ), (1116952/3048227:ℚ), (325405/937916:ℚ), (308433/937916:ℚ), (10452/33497:ℚ), (39711/133988:ℚ), (830679/2947736:ℚ), (10278195/38320568:ℚ), (8568345/33530497:ℚ), (199300/817817:ℚ), (15600097/67060994:ℚ), (2129299/9580142:ℚ), (105/494:ℚ), (201/988:ℚ), (831/4264:ℚ), (429/2296:ℚ), (4425/24682:ℚ), (570/3311:ℚ), (313/1892:ℚ), (7/44:ℚ)]
}

theorem cut44_0_valid:validCut cut44_0:=by
  refine ⟨by decide,?_,?_,?_,?_⟩
  · unfold checkedFlow
    decide +kernel
  · decide +kernel
  · decide +kernel
  · intro i
    fin_cases i <;> decide +kernel

#print axioms cut44_0_valid

def cut44_1:CutData 44 := {
  cut := 12,
  threshold := [9, 8, 6, 5, 4, 3, 2, 1, 0, 0, 0, 0, 0],
  height := 8, width := 9,
  entries := [(0:ℚ), (72933460/13633279:ℚ), (46027932/13633279:ℚ), (197959180/95432953:ℚ), (117657524/95432953:ℚ), (9558168/13633279:ℚ), (66119652/177232627:ℚ), (64728/368467:ℚ), (809100/13633279:ℚ), (26415537/13633279:ℚ), (33980832/13633279:ℚ), (222598848/95432953:ℚ), (178244544/95432953:ℚ), (127352340/95432953:ℚ), (151636128/177232627:ℚ), (85635144/177232627:ℚ), (3106944/13633279:ℚ), (0:ℚ), (18/43:ℚ), (240/301:ℚ), (11904/12341:ℚ), (11160/12341:ℚ), (107880/160433:ℚ), (151032/435461:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (25/301:ℚ), (2560/12341:ℚ), (3720/12341:ℚ), (49600/160433:ℚ), (89900/435461:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (180/12341:ℚ), (540/12341:ℚ), (11160/160433:ℚ), (27900/435461:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (27/12341:ℚ), (1152/160433:ℚ), (4464/435461:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (6/22919:ℚ), (336/435461:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (9/435461:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ)],
  xleft := (45727937/54533116:ℚ), xright := (90832867/109066232:ℚ),
  ys := [(27192273/13633279:ℚ), (25376424/13633279:ℚ), (47380557/27266558:ℚ), (44250801/27266558:ℚ), (289433283/190865906:ℚ), (7035372075/4962513556:ℚ), (13162739767/9925027112:ℚ), (92643739/74624264:ℚ), (412241299/354465254:ℚ), (193246518/177232627:ℚ), (725333439/708930508:ℚ), (4768748301/4962513556:ℚ), (2380826163/2481256778:ℚ), (30852687/34702892:ℚ), (40890927/49575560:ℚ), (37987483/49575560:ℚ), (12368627/17351446:ℚ), (11522543/17351446:ℚ), (558989475/902275192:ℚ), (28724413667/49625135560:ℚ), (6719135107/12406283890:ℚ), (359779185/708930508:ℚ), (675248025/1417861016:ℚ), (4442121303/9925027112:ℚ), (475073803/1127843990:ℚ), (223871546/563921995:ℚ), (26004347/69405784:ℚ), (24575673/69405784:ℚ), (830579/2478778:ℚ), (7869961/24787780:ℚ), (26739777/88774840:ℚ), (2839596087/9925027112:ℚ), (675087597/2481256778:ℚ), (642706591/2481256778:ℚ), (12250875437/49625135560:ℚ), (151794319/644482280:ℚ), (195903/870922:ℚ), (97008601/451137596:ℚ), (185646277/902275192:ℚ), (68383389/347028920:ℚ), (16387239/86757230:ℚ), (17293281/95432953:ℚ), (18975751/109066232:ℚ), (18233365/109066232:ℚ)]
}

theorem cut44_1_valid:validCut cut44_1:=by
  refine ⟨by decide,?_,?_,?_,?_⟩
  · unfold checkedFlow
    decide +kernel
  · decide +kernel
  · decide +kernel
  · intro i
    fin_cases i <;> decide +kernel

#print axioms cut44_1_valid

def cut44_2:CutData 44 := {
  cut := 10,
  threshold := [9, 7, 6, 5, 4, 3, 2, 1, 0, 0, 0],
  height := 8, width := 9,
  entries := [(0:ℚ), (1953647191/354465254:ℚ), (58979511/16112057:ℚ), (266349268/112784399:ℚ), (165674044/112784399:ℚ), (98246502/112784399:ℚ), (54529744/112784399:ℚ), (3912448/16112057:ℚ), (1650564/16112057:ℚ), (35/22:ℚ), (1020/473:ℚ), (1275/602:ℚ), (21760/12341:ℚ), (15810/12341:ℚ), (126480/160433:ℚ), (152830/435461:ℚ), (0:ℚ), (0:ℚ), (135/473:ℚ), (3825/6622:ℚ), (9180/12341:ℚ), (9180/12341:ℚ), (94860/160433:ℚ), (142290/435461:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (150/3311:ℚ), (16320/135751:ℚ), (2295/12341:ℚ), (32640/160433:ℚ), (63240/435461:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (120/19393:ℚ), (765/38786:ℚ), (765/22919:ℚ), (14280/435461:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (27/38786:ℚ), (612/252109:ℚ), (3213/870922:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (15/252109:ℚ), (1785/9580142:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (15/4790071:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ)],
  xleft := (37/44:ℚ), xright := (594010085/708930508:ℚ),
  ys := [(21/11:ℚ), (840/473:ℚ), (1563/946:ℚ), (5421/3526:ℚ), (35319/24682:ℚ), (854943/641732:ℚ), (30256865/24385816:ℚ), (4027175/3483688:ℚ), (10322935/9580142:ℚ), (4813518/4790071:ℚ), (741644895/708930508:ℚ), (4806808365/4962513556:ℚ), (4455982437/4962513556:ℚ), (2067980205/2481256778:ℚ), (99842253/128896456:ℚ), (92917085/128896456:ℚ), (86591015/128896456:ℚ), (80808409/128896456:ℚ), (132157573/225568798:ℚ), (104654205/190865906:ℚ), (637535355/1240628389:ℚ), (341914575/708930508:ℚ), (642705021/1417861016:ℚ), (604897197/1417861016:ℚ), (570096247/1417861016:ℚ), (342378065/902275192:ℚ), (161771345/451137596:ℚ), (153068813/451137596:ℚ), (20716599/64448228:ℚ), (4912668/16112057:ℚ), (410555835/1417861016:ℚ), (390338475/1417861016:ℚ), (200053395/763463624:ℚ), (2478014113/9925027112:ℚ), (295445264/1240628389:ℚ), (1089115/4790071:ℚ), (7002085/32224114:ℚ), (13396011/64448228:ℚ), (25651515/128896456:ℚ), (172065741/902275192:ℚ), (165021495/902275192:ℚ), (1742326455/9925027112:ℚ), (119546267/708930508:ℚ), (114920423/708930508:ℚ)]
}

theorem cut44_2_valid:validCut cut44_2:=by
  refine ⟨by decide,?_,?_,?_,?_⟩
  · unfold checkedFlow
    decide +kernel
  · decide +kernel
  · decide +kernel
  · intro i
    fin_cases i <;> decide +kernel

#print axioms cut44_2_valid

def cut44_3:CutData 44 := {
  cut := 12,
  threshold := [9, 7, 6, 5, 4, 3, 2, 1, 0, 0, 0, 0, 0],
  height := 8, width := 9,
  entries := [(0:ℚ), (70214884/13633279:ℚ), (43697724/13633279:ℚ), (184366300/95432953:ℚ), (106783220/95432953:ℚ), (8393064/13633279:ℚ), (56022084/177232627:ℚ), (2006568/13633279:ℚ), (809100/13633279:ℚ), (21/11:ℚ), (1152/473:ℚ), (7440/3311:ℚ), (238080/135751:ℚ), (161820/135751:ℚ), (172608/252109:ℚ), (1359288/4790071:ℚ), (0:ℚ), (0:ℚ), (18/43:ℚ), (240/301:ℚ), (11904/12341:ℚ), (11160/12341:ℚ), (107880/160433:ℚ), (151032/435461:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (25/301:ℚ), (2560/12341:ℚ), (3720/12341:ℚ), (49600/160433:ℚ), (89900/435461:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (180/12341:ℚ), (540/12341:ℚ), (11160/160433:ℚ), (27900/435461:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (27/12341:ℚ), (1152/160433:ℚ), (4464/435461:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (6/22919:ℚ), (336/435461:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (9/435461:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ)],
  xleft := (37/44:ℚ), xright := (91512511/109066232:ℚ),
  ys := [(21/11:ℚ), (840/473:ℚ), (1563/946:ℚ), (5421/3526:ℚ), (35319/24682:ℚ), (854943/641732:ℚ), (30256865/24385816:ℚ), (4027175/3483688:ℚ), (10322935/9580142:ℚ), (4813518/4790071:ℚ), (17966163/19160284:ℚ), (117422985/134121988:ℚ), (115541229/130592462:ℚ), (313596933/381731812:ℚ), (7573083/9915112:ℚ), (7050455/9915112:ℚ), (1643225/2478778:ℚ), (10738409/17351446:ℚ), (522034911/902275192:ℚ), (5376049099/9925027112:ℚ), (1260054527/2481256778:ℚ), (338002641/708930508:ℚ), (635560041/1417861016:ℚ), (598361217/1417861016:ℚ), (987186685/2481256778:ℚ), (42359827/112784399:ℚ), (24640271/69405784:ℚ), (23320797/69405784:ℚ), (789263/2478778:ℚ), (1497653/4957556:ℚ), (31296849/109066232:ℚ), (142543173/522369848:ℚ), (644574825/2481256778:ℚ), (614279605/2481256778:ℚ), (2344027597/9925027112:ℚ), (319764301/1417861016:ℚ), (6946347/32224114:ℚ), (13291231/64448228:ℚ), (178179493/902275192:ℚ), (13135641/69405784:ℚ), (3149835/17351446:ℚ), (16630080/95432953:ℚ), (18258523/109066232:ℚ), (17553721/109066232:ℚ)]
}

theorem cut44_3_valid:validCut cut44_3:=by
  refine ⟨by decide,?_,?_,?_,?_⟩
  · unfold checkedFlow
    decide +kernel
  · decide +kernel
  · decide +kernel
  · intro i
    fin_cases i <;> decide +kernel

#print axioms cut44_3_valid

def extCert44:List (ExtRow 44×ℚ) := [
  (.inl (.strong 0), (220517592694779/525123259468808:ℚ)),
  (.inl (.orderedY 0 1), (9582357089139/7096260263092:ℚ)),
  (.inl (.deficit 1), (220517592694779/262561629734404:ℚ)),
  (.inl (.orderedY 1 2), (5696110529853/3548130131546:ℚ)),
  (.inl (.strong 2), (220517592694779/525123259468808:ℚ)),
  (.inl (.orderedY 2 3), (52963382537487/35481301315460:ℚ)),
  (.inl (.deficit 3), (121775001635725514761/2761701990035381593200:ℚ)),
  (.inl (.strong 3), (23816160781255893007/71732519221698223200:ℚ)),
  (.inl (.orderedX 3 4), (17296084607259/131280814867202:ℚ)),
  (.inl (.orderedY 3 4), (146690406632859/131280814867202:ℚ)),
  (.inl (.orderedX 4 5), (6894858429981/7096260263092:ℚ)),
  (.inl (.deficit 5), (290500582134963/262561629734404:ℚ)),
  (.inl (.orderedX 5 6), (122034787389/173079518612:ℚ)),
  (.inl (.deficit 6), (563678937142435/525123259468808:ℚ)),
  (.inl (.orderedX 6 7), (956022367511/2027502932312:ℚ)),
  (.inl (.strong 7), (207953673688067/403940968822160:ℚ)),
  (.inl (.orderedX 7 8), (131548210336/466859227835:ℚ)),
  (.inl (.strong 8), (643887193606421/1312808148672020:ℚ)),
  (.inl (.orderedX 8 9), (998525101221/7096260263092:ℚ)),
  (.inl (.strong 9), (30543384734574/65640407433601:ℚ)),
  (.inl (.orderedX 9 10), (88621240293/1774065065773:ℚ)),
  (.inl (.strong 10), (233568022924389/525123259468808:ℚ)),
  (.inl (.strong 11), (220452079361025/525123259468808:ℚ)),
  (.inl (.deficit 12), (2155869547379193/2625616297344040:ℚ)),
  (.inl (.pair 12), (41169076907307/5251232594688080:ℚ)),
  (.inl (.strong 13), (126018526970170617/325576420870660960:ℚ)),
  (.inl (.orderedX 13 14), (132439840721979/2114132603056240:ℚ)),
  (.inl (.strong 14), (9096898261809051/25158177976369256:ℚ)),
  (.inl (.orderedX 14 15), (487724843905050291/2767399577400618160:ℚ)),
  (.inl (.old 15), (54869429509049819/162788210435330480:ℚ)),
  (.inl (.strong 15), (361617781534323/395342796771516880:ℚ)),
  (.inl (.deficit 16), (382042550477003023/893135316712759120:ℚ)),
  (.inl (.pair 16), (13516353757620777149/66092013436744174880:ℚ)),
  (.inl (.deficit 17), (34404538513390712263/99138020155116262320:ℚ)),
  (.inl (.pair 17), (48551245862418954737/198276040310232524640:ℚ)),
  (.inl (.deficit 18), (29269857034977041863/107399521834709284180:ℚ)),
  (.inl (.pair 18), (60598909372150097387/214799043669418568360:ℚ)),
  (.inl (.pair 19), (51870626905487203337/460283665005896932200:ℚ)),
  (.inl (.old 19), (140705301109785237913/690425497508845398300:ℚ)),
  (.inl (.pair 20), (1275332732149123133/3662734734794935800:ℚ)),
  (.inl (.strong 20), (257101708290710617/3662734734794935800:ℚ)),
  (.inl (.mean 21), (45345284458352382579/306855776670597954800:ℚ)),
  (.inl (.old 21), (10067743788667184401/43836539524371136400:ℚ)),
  (.inl (.mean 22), (8252695985474100689/43836539524371136400:ℚ)),
  (.inl (.old 22), (198999032122044550177/920567330011793864400:ℚ)),
  (.inl (.mean 23), (11821355609703953429/52390010651077699600:ℚ)),
  (.inl (.old 23), (69089460428667404969/339156384741187213200:ℚ)),
  (.inl (.mean 24), (2235425632937801509929/8591961746776742734400:ℚ)),
  (.inl (.old 24), (1651358559877456543357/8591961746776742734400:ℚ)),
  (.inl (.mean 25), (193059139019217574699/660920134367441748800:ℚ)),
  (.inl (.old 25), (32725402135107291391/180250945736575022400:ℚ)),
  (.inl (.mean 26), (1898104625037082419/5901072628280729900:ℚ)),
  (.inl (.old 26), (7085640286822439/41266242155809300:ℚ)),
  (.inl (.mean 27), (823844218380022341/2360429051312291960:ℚ)),
  (.inl (.old 27), (34887681965258823/214584459210208360:ℚ)),
  (.inl (.mean 28), (10604939232208900883/28325148615747503520:ℚ)),
  (.inl (.old 28), (1190610313326714647/7725040531567500960:ℚ)),
  (.inl (.mean 29), (2966358113408153291/7453986477828290400:ℚ)),
  (.inl (.old 29), (5649769021750808861/38625202657837504800:ℚ)),
  (.inl (.mean 30), (1118889887548492167/2665000541804200600:ℚ)),
  (.inl (.old 30), (370368105367435111/2665000541804200600:ℚ)),
  (.inl (.mean 31), (8037354695161292597539/18257918711900578310600:ℚ)),
  (.inl (.old 31), (658212326731847370451/4979432375972884993800:ℚ)),
  (.inl (.mean 32), (2682789428595644326099/5842533987808185059392:ℚ)),
  (.inl (.old 32), (2206071463952072049101/17527601963424555178176:ℚ)),
  (.inl (.mean 33), (257286488612792361/539526640299952448:ℚ)),
  (.inl (.old 33), (453071645628051691/3776686482099667136:ℚ)),
  (.inl (.mean 34), (151400801842374747101/306855776670597954800:ℚ)),
  (.inl (.old 34), (406822788332001961/3554314015489551600:ℚ)),
  (.inl (.mean 35), (5384127004533689017/10581233678296481200:ℚ)),
  (.inl (.old 35), (3469938651340905983/31743701034889443600:ℚ)),
  (.inl (.mean 36), (89307641411452437/170665059327362600:ℚ)),
  (.inl (.old 36), (1621208156580911/15515005393396600:ℚ)),
  (.inl (.mean 37), (6810741618356450783/15590253169554573510:ℚ)),
  (.inl (.pair 37), (141698283477288968/708647871343389705:ℚ)),
  (.inl (.mean 38), (1088444667060222293/2398500487623780540:ℚ)),
  (.inl (.pair 38), (4394976632657873/22952157776304120:ℚ)),
  (.inl (.mean 39), (3880557197043428547/8261501679593021860:ℚ)),
  (.inl (.pair 39), (275674984934003973/1502091214471458520:ℚ)),
  (.inl (.mean 40), (457620055905912509/944171620524916784:ℚ)),
  (.inl (.pair 40), (816793693826813/4639663982923424:ℚ)),
  (.inl (.mean 41), (238102221942839/477384781335280:ℚ)),
  (.inl (.pair 41), (1774952807201771/10502465189376160:ℚ)),
  (.inl (.mean 42), (473598922715693/924933013837105:ℚ)),
  (.inl (.pair 42), (347782791498691/2141950137306980:ℚ)),
  (.inl (.mean 43), (344320195082359/656404074336010:ℚ)),
  (.inl (.pair 43), (102469730494633/656404074336010:ℚ)),
  (.inr (some cut44_0), (1134542892719/3895589142900:ℚ)),
  (.inr (some cut44_1), (68217168197/155823565716:ℚ)),
  (.inr (some cut44_2), (330875423/3995476044:ℚ)),
  (.inr (some cut44_3), (733013507831/3895589142900:ℚ))]

theorem extCert44_valid:extCertValid extCert44:=by
  unfold extCert44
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
  · exact ⟨cut44_0_valid,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨cut44_1_valid,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨cut44_2_valid,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨cut44_3_valid,by decide +kernel⟩
  exact ext_valid_nil

theorem extCert44_eq:∀ k,extVector extCert44 k=target (12/1685:ℚ) k:=by
  intro k
  rw [←targetFast_eq]
  rcases k with k|⟨k|⟨k|k⟩⟩ <;> fin_cases k <;> decide +kernel

theorem strong_active_44_sorted {F:ℝ→ℝ}{c:Fin 44→NNReal}{B:ℝ}
    (M:Recurrences F c B univ)(hF:StageShape F)(muB:F 0≤B)
    (bounds:∀ i∈(univ:Finset (Fin 44)),(c i:ℝ)≤B)
    (act:∀ i:Fin 44, B≤F (c i))(sorted:Antitone c):
    1673*M.RB univ≤1685*M.HB univ:=by
  have H:=extended_sorted_bound (by decide : 0<44) (12/1685:ℚ) extCert44 extCert44_valid extCert44_eq M hF muB bounds act sorted
  norm_num at H
  linarith only [H]

#print axioms extCert44_valid
#print axioms extCert44_eq
#print axioms strong_active_44_sorted
end
end StrongAverage
end HeterogeneousSure
end OrderValue
