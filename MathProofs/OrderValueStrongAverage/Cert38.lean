import MathProofs.OrderValueStrongAverage.ExtendedCertificate
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def cut38_0:CutData 38 := {
  cut := 2,
  threshold := [8, 7, 6],
  height := 3, width := 8,
  entries := [(0:ℚ), (126/19:ℚ), (3780/703:ℚ), (2975/703:ℚ), (2244/703:ℚ), (1584/703:ℚ), (992/703:ℚ), (465/703:ℚ), (7/19:ℚ), (432/703:ℚ), (525/703:ℚ), (544/703:ℚ), (495/703:ℚ), (384/703:ℚ), (217/703:ℚ), (0:ℚ), (6/703:ℚ), (15/703:ℚ), (24/703:ℚ), (30/703:ℚ), (30/703:ℚ), (21/703:ℚ), (0:ℚ), (0:ℚ)],
  xleft := (31/38:ℚ), xright := (31/38:ℚ),
  ys := [(42/19:ℚ), (1428/703:ℚ), (2625/1406:ℚ), (12067/7030:ℚ), (660361/418285:ℚ), (1336816/920227:ℚ), (118154647/88341792:ℚ), (15550327/12620256:ℚ), (17920643/15775320:ℚ), (148967/142120:ℚ), (2036123/2103376:ℚ), (63043/70448:ℚ), (29171/35224:ℚ), (7949/10360:ℚ), (71629/100640:ℚ), (39917/60384:ℚ), (969857/1577532:ℚ), (53131/92796:ℚ), (1156181/2165240:ℚ), (1079819/2165240:ℚ), (100997/216524:ℚ), (229749/525844:ℚ), (156741/382432:ℚ), (736239/1912160:ℚ), (519487/1434120:ℚ), (685199/2007768:ℚ), (1292911/4015536:ℚ), (4478745/14723632:ℚ), (1513191/5258440:ℚ), (1433349/5258440:ℚ), (91/352:ℚ), (1469/5984:ℚ), (611/2618:ℚ), (793/3570:ℚ), (3289/15540:ℚ), (1703/8436:ℚ), (271/1406:ℚ), (7/38:ℚ)]
}

theorem cut38_0_valid:validCut cut38_0:=by
  refine ⟨by decide,?_,?_,?_,?_⟩
  · unfold checkedFlow
    decide +kernel
  · decide +kernel
  · decide +kernel
  · intro i
    fin_cases i <;> decide +kernel

#print axioms cut38_0_valid

def cut38_1:CutData 38 := {
  cut := 29,
  threshold := [7, 6, 5, 4, 3, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  height := 7, width := 7,
  entries := [(0:ℚ), (27/19:ℚ), (180/703:ℚ), (28/703:ℚ), (18/3515:ℚ), (6/11951:ℚ), (4/131461:ℚ), (87/19:ℚ), (1305/703:ℚ), (348/703:ℚ), (348/3515:ℚ), (174/11951:ℚ), (174/131461:ℚ), (0:ℚ), (2030/703:ℚ), (1218/703:ℚ), (2088/3515:ℚ), (1624/11951:ℚ), (2436/131461:ℚ), (0:ℚ), (0:ℚ), (1218/703:ℚ), (4698/3515:ℚ), (6264/11951:ℚ), (14616/131461:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (3393/3515:ℚ), (10179/11951:ℚ), (40716/131461:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (5655/11951:ℚ), (50895/131461:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (22620/131461:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ)],
  xleft := (16/19:ℚ), xright := (16/19:ℚ),
  ys := [(28/19:ℚ), (966/703:ℚ), (2702/2109:ℚ), (12596/10545:ℚ), (465852/418285:ℚ), (50297/48433:ℚ), (2673632/2760681:ℚ), (118755/131461:ℚ), (1661972/1971915:ℚ), (517036/657305:ℚ), (96546/131461:ℚ), (172162/250971:ℚ), (8468/13209:ℚ), (13197/22015:ℚ), (1764/3145:ℚ), (991/1887:ℚ), (64692/131461:ℚ), (10706/23199:ℚ), (117234/270655:ℚ), (110136/270655:ℚ), (62140/162393:ℚ), (142051/394383:ℚ), (4056/11951:ℚ), (517/1615:ℚ), (2852/9435:ℚ), (23904/83657:ℚ), (67862/250971:ℚ), (235726/920227:ℚ), (159684/657305:ℚ), (454813/1971915:ℚ), (86452/394383:ℚ), (39/187:ℚ), (260/1309:ℚ), (338/1785:ℚ), (234/1295:ℚ), (364/2109:ℚ), (116/703:ℚ), (3/19:ℚ)]
}

theorem cut38_1_valid:validCut cut38_1:=by
  refine ⟨by decide,?_,?_,?_,?_⟩
  · unfold checkedFlow
    decide +kernel
  · decide +kernel
  · decide +kernel
  · intro i
    fin_cases i <;> decide +kernel

#print axioms cut38_1_valid

def cut38_2:CutData 38 := {
  cut := 10,
  threshold := [8, 7, 5, 4, 3, 2, 1, 0, 0, 0, 0],
  height := 7, width := 8,
  entries := [(0:ℚ), (2508669/525844:ℚ), (393795/131461:ℚ), (955851/525844:ℚ), (277095/262922:ℚ), (15795/27676:ℚ), (35880/131461:ℚ), (4485/47804:ℚ), (852705/525844:ℚ), (546025/262922:ℚ), (53145/27676:ℚ), (197457/131461:ℚ), (14625/14212:ℚ), (14625/23902:ℚ), (156975/525844:ℚ), (0:ℚ), (225/703:ℚ), (420/703:ℚ), (486/703:ℚ), (7020/11951:ℚ), (43875/131461:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (40/703:ℚ), (96/703:ℚ), (2160/11951:ℚ), (18720/131461:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (6/703:ℚ), (280/11951:ℚ), (3780/131461:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (12/11951:ℚ), (336/131461:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (10/131461:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ)],
  xleft := (881147/1051688:ℚ), xright := (12214963/14723632:ℚ),
  ys := [(418859/262922:ℚ), (392679/262922:ℚ), (1104733/788766:ℚ), (5181829/3943830:ℚ), (11347569/9202270:ℚ), (2131051/1840454:ℚ), (353327/324786:ℚ), (268905/262922:ℚ), (3794869/3943830:ℚ), (108277/119510:ℚ), (28257/30932:ℚ), (81687/96866:ℚ), (5737287/7361816:ℚ), (26541667/36809080:ℚ), (1294107/1937320:ℚ), (27369941/44170896:ℚ), (50847739/88341792:ℚ), (6757129/12620256:ℚ), (18360147/36809080:ℚ), (8564959/18404540:ℚ), (6402587/14723632:ℚ), (315361/774928:ℚ), (1404023/3680908:ℚ), (26359679/73618160:ℚ), (21241523/63101280:ℚ), (27999637/88341792:ℚ), (1650079/5521362:ℚ), (30551/108262:ℚ), (2455483/9202270:ℚ), (2324947/9202270:ℚ), (92809/387464:ℚ), (478257/2103376:ℚ), (6363565/29447264:ℚ), (4780301/23247840:ℚ), (21629819/110427240:ℚ), (2062649/11042724:ℚ), (2625349/14723632:ℚ), (2508669/14723632:ℚ)]
}

theorem cut38_2_valid:validCut cut38_2:=by
  refine ⟨by decide,?_,?_,?_,?_⟩
  · unfold checkedFlow
    decide +kernel
  · decide +kernel
  · decide +kernel
  · intro i
    fin_cases i <;> decide +kernel

#print axioms cut38_2_valid

def extCert38:List (ExtRow 38×ℚ) := [
  (.inl (.strong 0), (414267755/995667944:ℚ)),
  (.inl (.orderedY 0 1), (1756574621/1493501916:ℚ)),
  (.inl (.mean 1), (1180031972625097/5642112707214984:ℚ)),
  (.inl (.strong 1), (3514997889007013/11284225414429968:ℚ)),
  (.inl (.orderedY 1 2), (6854914208600867/5642112707214984:ℚ)),
  (.inl (.strong 2), (414267755/995667944:ℚ)),
  (.inl (.orderedY 2 3), (6516378966037349/5642112707214984:ℚ)),
  (.inl (.deficit 3), (49877300886761/3761408471476656:ℚ)),
  (.inl (.old 3), (3080142606867979/11284225414429968:ℚ)),
  (.inl (.orderedY 3 4), (244661117373587/341946224679696:ℚ)),
  (.inl (.deficit 4), (35042928529551/113982074893232:ℚ)),
  (.inl (.orderedX 4 5), (59806159584229/113982074893232:ℚ)),
  (.inl (.deficit 5), (869271116534/861128313067:ℚ)),
  (.inl (.orderedX 5 6), (435548979004595/1253802823825552:ℚ)),
  (.inl (.deficit 6), (1697272499590385/1736034679143072:ℚ)),
  (.inl (.orderedX 6 7), (4555458573936145/22568450828859936:ℚ)),
  (.inl (.deficit 7), (232407959809009/248004954163296:ℚ)),
  (.inl (.orderedX 7 8), (33128086027951/341946224679696:ℚ)),
  (.inl (.deficit 8), (18451193376115/20667079513608:ℚ)),
  (.inl (.orderedX 8 9), (45437219869757/1253802823825552:ℚ)),
  (.inl (.strong 9), (473362341989/1117139433168:ℚ)),
  (.inl (.orderedX 9 10), (78709556410085/3761408471476656:ℚ)),
  (.inl (.deficit 10), (455112947749505/537344067353808:ℚ)),
  (.inl (.strong 11), (89762307584385/227964149786464:ℚ)),
  (.inl (.orderedX 11 12), (4391664471265/113982074893232:ℚ)),
  (.inl (.pair 12), (45316429141079/341946224679696:ℚ)),
  (.inl (.strong 12), (205004051298587/683892449359392:ℚ)),
  (.inl (.old 13), (70328076733/483521245305:ℚ)),
  (.inl (.strong 13), (502465567761/2578779974960:ℚ)),
  (.inl (.old 14), (16921593604831/87678519148640:ℚ)),
  (.inl (.strong 14), (21661351536007/175357038297280:ℚ)),
  (.inl (.old 15), (37373735046985/157821334467552:ℚ)),
  (.inl (.strong 15), (6081944363315/105214222978368:ℚ)),
  (.inl (.pair 16), (708875939965/134083979283408:ℚ)),
  (.inl (.old 16), (1120747667824805/4123082362964796:ℚ)),
  (.inl (.pair 17), (12540948922483/107793002953328:ℚ)),
  (.inl (.old 17), (15989910334721/80844752214996:ℚ)),
  (.inl (.pair 18), (442272729927/2026184266040:ℚ)),
  (.inl (.old 18), (290745988363/2239466820360:ℚ)),
  (.inl (.pair 19), (402040037471/1289389987480:ℚ)),
  (.inl (.old 19), (6366100163/94345608840:ℚ)),
  (.inl (.mean 20), (25941582158105/130486266732976:ℚ)),
  (.inl (.old 20), (27281848074115/130486266732976:ℚ)),
  (.inl (.mean 21), (27807437285855/116750870234768:ℚ)),
  (.inl (.old 21), (1304039840036405/6654799603381776:ℚ)),
  (.inl (.mean 22), (9620856997203/35071407659456:ℚ)),
  (.inl (.old 22), (19349595942997/105214222978368:ℚ)),
  (.inl (.mean 23), (701049211939961/2279641497864640:ℚ)),
  (.inl (.old 23), (394010076391013/2279641497864640:ℚ)),
  (.inl (.mean 24), (3467891769097823/10258386740390880:ℚ)),
  (.inl (.old 24), (715137959415811/4396451460167520:ℚ)),
  (.inl (.mean 25), (8255175582665/22545904923936:ℚ)),
  (.inl (.old 25), (72580809152245/473464003402656:ℚ)),
  (.inl (.mean 26), (199363464112205/508535411062112:ℚ)),
  (.inl (.old 26), (31529729074385/217943747598048:ℚ)),
  (.inl (.mean 27), (2326564290019929/5593889521683232:ℚ)),
  (.inl (.old 27), (2294222953941971/16781668565049696:ℚ)),
  (.inl (.mean 28), (6547225152802793/14949187514843120:ℚ)),
  (.inl (.old 28), (5801430412957457/44847562544529360:ℚ)),
  (.inl (.mean 29), (6852140095263817/14949187514843120:ℚ)),
  (.inl (.old 29), (1832171823498811/14949187514843120:ℚ)),
  (.inl (.mean 30), (292714141175/613331453504:ℚ)),
  (.inl (.old 30), (213923350625/1839994360512:ℚ)),
  (.inl (.mean 31), (5158822926765/10426634709568:ℚ)),
  (.inl (.old 31), (493430633405/4468557732672:ℚ)),
  (.inl (.mean 32), (380607084103/744759622112:ℚ)),
  (.inl (.old 32), (547389697193/5213317354784:ℚ)),
  (.inl (.mean 33), (3740672561609/7109069120160:ℚ)),
  (.inl (.old 33), (304530935413/3046743908640:ℚ)),
  (.inl (.mean 34), (2089901529659/3868169962440:ℚ)),
  (.inl (.old 34), (138171126902/1450563735915:ℚ)),
  (.inl (.mean 35), (971316949855/2099863693896:ℚ)),
  (.inl (.pair 35), (1335702355385/7349522928636:ℚ)),
  (.inl (.mean 36), (13074167390045/27298228020648:ℚ)),
  (.inl (.pair 36), (168343129915/969987797688:ℚ)),
  (.inl (.mean 37), (7070888599/14306176248:ℚ)),
  (.inl (.pair 37), (45092820697/271817348712:ℚ)),
  (.inr (some cut38_0), (1693309/6550447:ℚ)),
  (.inr (some cut38_2), (4857138/6550447:ℚ))]

theorem extCert38_valid:extCertValid extCert38:=by
  unfold extCert38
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
  · exact ⟨cut38_0_valid,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨cut38_2_valid,by decide +kernel⟩
  exact ext_valid_nil

theorem extCert38_eq:∀ k,extVector extCert38 k=target (245/30381:ℚ) k:=by
  intro k
  rw [←targetFast_eq]
  rcases k with k|⟨k|⟨k|k⟩⟩ <;> fin_cases k <;> decide +kernel

theorem strong_active_38_sorted {F:ℝ→ℝ}{c:Fin 38→NNReal}{B:ℝ}
    (M:Recurrences F c B univ)(hF:StageShape F)(muB:F 0≤B)
    (bounds:∀ i∈(univ:Finset (Fin 38)),(c i:ℝ)≤B)
    (act:∀ i:Fin 38, B≤F (c i))(sorted:Antitone c):
    30136*M.RB univ≤30381*M.HB univ:=by
  have H:=extended_sorted_bound (by decide : 0<38) (245/30381:ℚ) extCert38 extCert38_valid extCert38_eq M hF muB bounds act sorted
  norm_num at H
  linarith only [H]

#print axioms extCert38_valid
#print axioms extCert38_eq
#print axioms strong_active_38_sorted
end
end StrongAverage
end HeterogeneousSure
end OrderValue
