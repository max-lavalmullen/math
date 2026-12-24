import MathProofs.OrderValueStrongAverage.ExtendedCertificate
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def cut39_0:CutData 39 := {
  cut := 1,
  threshold := [7, 6],
  height := 2, width := 7,
  entries := [(0:ℚ), (76/13:ℚ), (185/39:ℚ), (48/13:ℚ), (35/13:ℚ), (68/39:ℚ), (11/13:ℚ), (2/13:ℚ), (10/39:ℚ), (4/13:ℚ), (4/13:ℚ), (10/39:ℚ), (2/13:ℚ), (0:ℚ)],
  xleft := (11/13:ℚ), xright := (11/13:ℚ),
  ys := [(56/39:ℚ), (994/741:ℚ), (11452/9139:ℚ), (7406/6327:ℚ), (629560/575757:ℚ), (1110927/1087541:ℚ), (718586/752913:ℚ), (95929/107559:ℚ), (29888/35853:ℚ), (27944/35853:ℚ), (339760/466089:ℚ), (39040/57239:ℚ), (6249136/9787869:ℚ), (308039/515151:ℚ), (4582/8177:ℚ), (38669/73593:ℚ), (53032/107559:ℚ), (12694/27417:ℚ), (27836/63973:ℚ), (106/259:ℚ), (1896/4921:ℚ), (2297/6327:ℚ), (36830/107559:ℚ), (50225/155363:ℚ), (427184/1398267:ℚ), (2828836/9787869:ℚ), (892952/3262623:ℚ), (846484/3262623:ℚ), (114752/466089:ℚ), (2795/11951:ℚ), (16366/73593:ℚ), (295979/1398267:ℚ), (24/119:ℚ), (206/1071:ℚ), (428/2331:ℚ), (10/57:ℚ), (4600/27417:ℚ), (119/741:ℚ), (2/13:ℚ)]
}

theorem cut39_0_valid:validCut cut39_0:=by
  refine ⟨by decide,?_,?_,?_,?_⟩
  · unfold checkedFlow
    decide +kernel
  · decide +kernel
  · decide +kernel
  · intro i
    fin_cases i <;> decide +kernel

#print axioms cut39_0_valid

def cut39_1:CutData 39 := {
  cut := 3,
  threshold := [8, 7, 6, 5],
  height := 4, width := 8,
  entries := [(0:ℚ), (84/13:ℚ), (1260/247:ℚ), (35700/9139:ℚ), (26180/9139:ℚ), (17952/9139:ℚ), (10912/9139:ℚ), (4960/9139:ℚ), (7/13:ℚ), (216/247:ℚ), (9450/9139:ℚ), (9520/9139:ℚ), (8415/9139:ℚ), (6336/9139:ℚ), (3472/9139:ℚ), (0:ℚ), (6/247:ℚ), (540/9139:ℚ), (840/9139:ℚ), (1020/9139:ℚ), (990/9139:ℚ), (672/9139:ℚ), (0:ℚ), (0:ℚ), (5/9139:ℚ), (16/9139:ℚ), (30/9139:ℚ), (40/9139:ℚ), (35/9139:ℚ), (0:ℚ), (0:ℚ), (0:ℚ)],
  xleft := (32/39:ℚ), xright := (32/39:ℚ),
  ys := [(28/13:ℚ), (490/247:ℚ), (16702/9139:ℚ), (46172/27417:ℚ), (297932/191919:ℚ), (359293/250971:ℚ), (10939795/8282043:ℚ), (84872/69597:ℚ), (1332928/1183149:ℚ), (410776/394383:ℚ), (4941160/5126979:ℚ), (2912120/3262623:ℚ), (142088/171717:ℚ), (131861/171717:ℚ), (473/663:ℚ), (48836/73593:ℚ), (864140/1398267:ℚ), (521402/904761:ℚ), (87382/162393:ℚ), (4300/8547:ℚ), (76492/162393:ℚ), (3415/7733:ℚ), (4955/11951:ℚ), (60560/155363:ℚ), (30184/82251:ℚ), (3386204/9787869:ℚ), (3196580/9787869:ℚ), (335728/1087541:ℚ), (499328/1708993:ℚ), (473189/1708993:ℚ), (1346897/5126979:ℚ), (140/561:ℚ), (932/3927:ℚ), (242/1071:ℚ), (502/2331:ℚ), (1300/6327:ℚ), (5380/27417:ℚ), (139/741:ℚ), (7/39:ℚ)]
}

theorem cut39_1_valid:validCut cut39_1:=by
  refine ⟨by decide,?_,?_,?_,?_⟩
  · unfold checkedFlow
    decide +kernel
  · decide +kernel
  · decide +kernel
  · intro i
    fin_cases i <;> decide +kernel

#print axioms cut39_1_valid

def cut39_2:CutData 39 := {
  cut := 9,
  threshold := [8, 7, 5, 4, 3, 2, 1, 0, 0, 0],
  height := 7, width := 8,
  entries := [(0:ℚ), (8622810/1708993:ℚ), (5666600/1708993:ℚ), (3602380/1708993:ℚ), (3480/2717:ℚ), (95526/131461:ℚ), (4350/11951:ℚ), (17400/131461:ℚ), (2451123/1708993:ℚ), (172800/89947:ℚ), (3182895/1708993:ℚ), (2616960/1708993:ℚ), (1888335/1708993:ℚ), (90828/131461:ℚ), (45675/131461:ℚ), (0:ℚ), (60/247:ℚ), (4320/9139:ℚ), (5220/9139:ℚ), (4640/9139:ℚ), (46980/155363:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (336/9139:ℚ), (840/9139:ℚ), (1160/9139:ℚ), (16240/155363:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (42/9139:ℚ), (120/9139:ℚ), (2610/155363:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (4/9139:ℚ), (180/155363:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (4/155363:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ)],
  xleft := (1436646/1708993:ℚ), xright := (1421566/1708993:ℚ),
  ys := [(8153516/5126979:ℚ), (7669186/5126979:ℚ), (2405424/1708993:ℚ), (1567622/1183149:ℚ), (134353420/107666559:ℚ), (14067497/11962951:ℚ), (483334/435897:ℚ), (1237919/1183149:ℚ), (389668/394383:ℚ), (10612/10659:ℚ), (4717430/5126979:ℚ), (535910/629629:ℚ), (2571412/3262623:ℚ), (26219777/35888853:ℚ), (24332741/35888853:ℚ), (67826518/107666559:ℚ), (9014440/15380937:ℚ), (645958/1183149:ℚ), (18277760/35888853:ℚ), (5691206/11962951:ℚ), (15971392/35888853:ℚ), (14961715/35888853:ℚ), (1079695/2760681:ℚ), (171254/466089:ℚ), (5316940/15380937:ℚ), (35065504/107666559:ℚ), (33082930/107666559:ℚ), (3472778/11962951:ℚ), (9855796/35888853:ℚ), (9335717/35888853:ℚ), (1707/6919:ℚ), (400370/1708993:ℚ), (2664416/11962951:ℚ), (22823422/107666559:ℚ), (1976972/9787869:ℚ), (1595590/8282043:ℚ), (6601720/35888853:ℚ), (901361/5126979:ℚ), (287427/1708993:ℚ)]
}

theorem cut39_2_valid:validCut cut39_2:=by
  refine ⟨by decide,?_,?_,?_,?_⟩
  · unfold checkedFlow
    decide +kernel
  · decide +kernel
  · decide +kernel
  · intro i
    fin_cases i <;> decide +kernel

#print axioms cut39_2_valid

def extCert39:List (ExtRow 39×ℚ) := [
  (.inl (.strong 0), (296014130/709880873:ℚ)),
  (.inl (.orderedY 0 1), (2585029028/2129642619:ℚ)),
  (.inl (.deficit 1), (7982333236515997/58792639150635390:ℚ)),
  (.inl (.old 1), (41049701828835803/176377917451906170:ℚ)),
  (.inl (.orderedY 1 2), (16771060531990609/13567532111685090:ℚ)),
  (.inl (.strong 2), (296014130/709880873:ℚ)),
  (.inl (.orderedY 2 3), (5580365821613857/4766970741943410:ℚ)),
  (.inl (.old 3), (5322588738571837/176377917451906170:ℚ)),
  (.inl (.strong 3), (43709446326779963/117585278301270780:ℚ)),
  (.inl (.orderedY 3 4), (514178838266020/534478537733049:ℚ)),
  (.inl (.pair 4), (4660813802388/59386504192561:ℚ)),
  (.inl (.orderedX 4 5), (40205680542044/59386504192561:ℚ)),
  (.inl (.deficit 5), (61134170021458/59386504192561:ℚ)),
  (.inl (.orderedX 5 6), (2199909128262/4568192630197:ℚ)),
  (.inl (.strong 6), (225957237276970/452251070389503:ℚ)),
  (.inl (.orderedX 6 7), (265656912201022/839894845009077:ℚ)),
  (.inl (.deficit 7), (18238268442502/19002145814685:ℚ)),
  (.inl (.orderedX 7 8), (266638484721956/1399824741681795:ℚ)),
  (.inl (.strong 8), (49329695982166/107678826283215:ℚ)),
  (.inl (.orderedX 8 9), (10099719700236/93321649445453:ℚ)),
  (.inl (.strong 9), (9828616527751/21535765256643:ℚ)),
  (.inl (.orderedX 9 10), (6587662454842/279964948336359:ℚ)),
  (.inl (.strong 10), (119210097765251/279964948336359:ℚ)),
  (.inl (.deficit 11), (45100133574588/59386504192561:ℚ)),
  (.inl (.pair 11), (2038232175276/59386504192561:ℚ)),
  (.inl (.deficit 12), (30520624269476/46884082257285:ℚ)),
  (.inl (.pair 12), (4151502835712/46884082257285:ℚ)),
  (.inl (.deficit 13), (25783598002229/46884082257285:ℚ)),
  (.inl (.pair 13), (13040031938671/93768164514570:ℚ)),
  (.inl (.old 14), (94239614849/506854943322:ℚ)),
  (.inl (.strong 14), (45665357911/337903295548:ℚ)),
  (.inl (.strong 15), (647871096050/2163880719567:ℚ)),
  (.inl (.orderedX 15 16), (6449529467240/28130449354371:ℚ)),
  (.inl (.pair 16), (20497027238308/41113733671773:ℚ)),
  (.inl (.strong 16), (1789318500434/59386504192561:ℚ)),
  (.inl (.pair 17), (75623680789612/247027895590905:ℚ)),
  (.inl (.strong 17), (26655377920238/247027895590905:ℚ)),
  (.inl (.pair 18), (196016467127912/576398423045445:ℚ)),
  (.inl (.strong 18), (42634669861738/576398423045445:ℚ)),
  (.inl (.mean 19), (289024608294/2022450607177:ℚ)),
  (.inl (.old 19), (461906737562/2022450607177:ℚ)),
  (.inl (.mean 20), (164386274908088/883810915336349:ℚ)),
  (.inl (.old 20), (567477211860172/2651432746009047:ℚ)),
  (.inl (.mean 21), (199420651983746/883810915336349:ℚ)),
  (.inl (.old 21), (532442834784514/2651432746009047:ℚ)),
  (.inl (.mean 22), (389151890751952/1484662604814025:ℚ)),
  (.inl (.old 22), (64635619798196/342614447264775:ℚ)),
  (.inl (.mean 23), (62715968161264/212094657830575:ℚ)),
  (.inl (.old 23), (112914738714236/636283973491725:ℚ)),
  (.inl (.mean 24), (489021152642/1497138761157:ℚ)),
  (.inl (.old 24), (750725013538/4491416283471:ℚ)),
  (.inl (.mean 25), (63275749063537/178159512577683:ℚ)),
  (.inl (.old 25), (84254044711883/534478537733049:ℚ)),
  (.inl (.mean 26), (1971015379242593/5166625864752807:ℚ)),
  (.inl (.old 26), (2307348640244587/15499877594258421:ℚ)),
  (.inl (.mean 27), (3494460932866668/8611043107921345:ℚ)),
  (.inl (.old 27), (1212048588759544/8611043107921345:ℚ)),
  (.inl (.mean 28), (1398960763743118/3266257730590855:ℚ)),
  (.inl (.old 28), (100442470933814/753751783982505:ℚ)),
  (.inl (.mean 29), (2347202219385785/5226012368945368:ℚ)),
  (.inl (.old 29), (1980338398026535/15678037106836104:ℚ)),
  (.inl (.mean 30), (349734609680529/746573195563624:ℚ)),
  (.inl (.old 30), (89495159507077/746573195563624:ℚ)),
  (.inl (.mean 31), (3798032922/7808689603:ℚ)),
  (.inl (.old 31), (889387766/7808689603:ℚ)),
  (.inl (.mean 32), (2337283971612/4646170313785:ℚ)),
  (.inl (.old 32), (503367593096/4646170313785:ℚ)),
  (.inl (.mean 33), (657105003974/1267137358305:ℚ)),
  (.inl (.old 33), (392182291726/3801412074915:ℚ)),
  (.inl (.mean 34), (719301541436/1654732314963:ℚ)),
  (.inl (.pair 34), (325472110592/1654732314963:ℚ)),
  (.inl (.mean 35), (14232688686908/31439913984297:ℚ)),
  (.inl (.pair 35), (453922338572/2418454921869:ℚ)),
  (.inl (.mean 36), (4920538240508/10479971328099:ℚ)),
  (.inl (.pair 36), (1878842461376/10479971328099:ℚ)),
  (.inl (.mean 37), (98176069832/202316048805:ℚ)),
  (.inl (.pair 37), (34678597934/202316048805:ℚ)),
  (.inl (.mean 38), (1774739704/3549404365:ℚ)),
  (.inl (.pair 38), (582220198/3549404365:ℚ)),
  (.inr (some cut39_1), (18060063/54606221:ℚ)),
  (.inr (some cut39_2), (36546158/54606221:ℚ))]

theorem extCert39_valid:extCertValid extCert39:=by
  unfold extCert39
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
  · exact ⟨cut39_1_valid,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨cut39_2_valid,by decide +kernel⟩
  exact ext_valid_nil

theorem extCert39_eq:∀ k,extVector extCert39 k=target (63/7985:ℚ) k:=by
  intro k
  rw [←targetFast_eq]
  rcases k with k|⟨k|⟨k|k⟩⟩ <;> fin_cases k <;> decide +kernel

theorem strong_active_39_sorted {F:ℝ→ℝ}{c:Fin 39→NNReal}{B:ℝ}
    (M:Recurrences F c B univ)(hF:StageShape F)(muB:F 0≤B)
    (bounds:∀ i∈(univ:Finset (Fin 39)),(c i:ℝ)≤B)
    (act:∀ i:Fin 39, B≤F (c i))(sorted:Antitone c):
    7922*M.RB univ≤7985*M.HB univ:=by
  have H:=extended_sorted_bound (by decide : 0<39) (63/7985:ℚ) extCert39 extCert39_valid extCert39_eq M hF muB bounds act sorted
  norm_num at H
  linarith only [H]

#print axioms extCert39_valid
#print axioms extCert39_eq
#print axioms strong_active_39_sorted
end
end StrongAverage
end HeterogeneousSure
end OrderValue
