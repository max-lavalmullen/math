import MathProofs.OrderValueStrongAverage.ExtendedCertificate
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def cut48_0:CutData 48 := {
  cut := 14,
  threshold := [9, 8, 7, 5, 4, 3, 2, 1, 0, 0, 0, 0, 0, 0, 0],
  height := 8, width := 9,
  entries := [(0:ℚ), (744315743/137217816:ℚ), (76741315/22869636:ℚ), (3846998/1905803:ℚ), (33468716/28587045:ℚ), (3689000/5717409:ℚ), (15283/46483:ℚ), (61132/418347:ℚ), (91698/1905803:ℚ), (294702457/137217816:ℚ), (46667975/17152227:ℚ), (38406689/15246424:ℚ), (57383296/28587045:ℚ), (24630926/17152227:ℚ), (1760180/1905803:ℚ), (213962/418347:ℚ), (3423392/17152227:ℚ), (0:ℚ), (34004347/68608908:ℚ), (42499847/45739272:ℚ), (10662587/9529015:ℚ), (18350956/17152227:ℚ), (4925869/5717409:ℚ), (3356990/5717409:ℚ), (5563012/17152227:ℚ), (0:ℚ), (0:ℚ), (455/4324:ℚ), (12376/48645:ℚ), (1547/4324:ℚ), (49504/139449:ℚ), (95914/418347:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (1001/48645:ℚ), (1547/25944:ℚ), (17017/185932:ℚ), (34034/418347:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (91/25944:ℚ), (1547/139449:ℚ), (17017/1115592:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (91/185932:ℚ), (1547/1115592:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (13/278898:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ)],
  xleft := (232335281/274435632:ℚ), xright := (230652353/274435632:ℚ),
  ys := [(15419109/7623212:ℚ), (10864553/5717409:ℚ), (81651401/45739272:ℚ), (383499197/228696360:ℚ), (46073983/29251860:ℚ), (6051153/4090504:ℚ), (4193817599/3018791952:ℚ), (357997513/274435632:ℚ), (2310755279/1886744970:ℚ), (361517731/314457495:ℚ), (90476499/83855332:ℚ), (23152307/22869636:ℚ), (10858385/11434818:ℚ), (67876719/76232120:ℚ), (396599221/457392720:ℚ), (2444090933/3018791952:ℚ), (51920899/68608908:ℚ), (133605083/188674497:ℚ), (303410269/457392720:ℚ), (9390076463/15093959760:ℚ), (21503651/36814536:ℚ), (34531858/62891499:ℚ), (173326921/335421328:ℚ), (2449733039/5031319920:ℚ), (433306813/943372485:ℚ), (7440811/17152227:ℚ), (1238307497/3018791952:ℚ), (11841085/30492848:ℚ), (2777541541/7546979880:ℚ), (1302061/3728745:ℚ), (333764315/1006263984:ℚ), (317370815/1006263984:ℚ), (75525013/251565996:ℚ), (269867767/943372485:ℚ), (4118442973/15093959760:ℚ), (786404459/3018791952:ℚ), (11386583/45739272:ℚ), (44926732/188674497:ℚ), (312804767/1372178160:ℚ), (366324877/1677106640:ℚ), (2395177/11434818:ℚ), (12643027/62891499:ℚ), (582881033/3018791952:ℚ), (65147089/351022320:ℚ), (1347293969/7546979880:ℚ), (10807249/62891499:ℚ), (499672849/3018791952:ℚ), (43783279/274435632:ℚ)]
}

theorem cut48_0_valid:validCut cut48_0:=by
  refine ⟨by decide,?_,?_,?_,?_⟩
  · unfold checkedFlow
    decide +kernel
  · decide +kernel
  · decide +kernel
  · intro i
    fin_cases i <;> decide +kernel

#print axioms cut48_0_valid

def cut48_1:CutData 48 := {
  cut := 13,
  threshold := [10, 8, 7, 5, 4, 3, 2, 1, 0, 0, 0, 0, 0, 0],
  height := 8, width := 10,
  entries := [(0:ℚ), (1554124313/274435632:ℚ), (124280081/34304454:ℚ), (68948787/30492848:ℚ), (31298717/22869636:ℚ), (54616699/68608908:ℚ), (3345923/7623212:ℚ), (15420547/68608908:ℚ), (7167727/68608908:ℚ), (320943/7623212:ℚ), (551250739/274435632:ℚ), (179887175/68608908:ℚ), (228941635/91478544:ℚ), (11758747/5717409:ℚ), (26021645/17152227:ℚ), (5747989/5717409:ℚ), (239785/418347:ℚ), (3973580/17152227:ℚ), (0:ℚ), (0:ℚ), (4881253/11434818:ℚ), (12580555/15246424:ℚ), (255034/248583:ℚ), (46391215/45739272:ℚ), (1611090/1905803:ℚ), (3404947/5717409:ℚ), (1918280/5717409:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (715/8648:ℚ), (2002/9729:ℚ), (7735/25944:ℚ), (85085/278898:ℚ), (85085/418347:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (143/9729:ℚ), (2275/51888:ℚ), (38675/557796:ℚ), (425425/6693552:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (39/17296:ℚ), (1365/185932:ℚ), (7735/743728:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (13/46483:ℚ), (455/557796:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (13/557796:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ)],
  xleft := (232031729/274435632:ℚ), xright := (1150160401/1372178160:ℚ),
  ys := [(15722661/7623212:ℚ), (11079569/5717409:ℚ), (83270345/45739272:ℚ), (391087997/228696360:ℚ), (2020137109/1257829980:ℚ), (252920377/167710664:ℚ), (4273955327/3018791952:ℚ), (364675657/274435632:ℚ), (50053057/40143510:ℚ), (367778491/314457495:ℚ), (2138617/1950124:ℚ), (23506451/22869636:ℚ), (11010161/11434818:ℚ), (75291609/76232120:ℚ), (419214961/457392720:ℚ), (2571336137/3018791952:ℚ), (41881541057/52828859160:ℚ), (7098043331/9605247120:ℚ), (368129033/533624840:ℚ), (19470890941/30187919520:ℚ), (3646328797/6037583904:ℚ), (2849444497/5031319920:ℚ), (1337991599/2515659960:ℚ), (17617005893/35219239440:ℚ), (1131272039/2401311780:ℚ), (426771941/960524712:ℚ), (1266710309/3018791952:ℚ), (798574567/2012527968:ℚ), (1031098259/2744356320:ℚ), (122190137/343044540:ℚ), (19361541/57267056:ℚ), (263149487/819052080:ℚ), (234023189/765635640:ℚ), (4393988857/15093959760:ℚ), (1047309457/3773489940:ℚ), (145385003/548871264:ℚ), (231478937/914785440:ℚ), (25565100839/105657718320:ℚ), (1529248639/6603607395:ℚ), (710260027/3201749040:ℚ), (1621327/7623212:ℚ), (256692731/1257829980:ℚ), (2957998843/15093959760:ℚ), (5685433049/30187919520:ℚ), (38275265087/211315436640:ℚ), (204650379/1173974648:ℚ), (34310831/204366960:ℚ), (222017759/1372178160:ℚ)]
}

theorem cut48_1_valid:validCut cut48_1:=by
  refine ⟨by decide,?_,?_,?_,?_⟩
  · unfold checkedFlow
    decide +kernel
  · decide +kernel
  · decide +kernel
  · intro i
    fin_cases i <;> decide +kernel

#print axioms cut48_1_valid

def cut48_2:CutData 48 := {
  cut := 14,
  threshold := [10, 8, 7, 5, 4, 3, 2, 1, 0, 0, 0, 0, 0, 0, 0],
  height := 8, width := 10,
  entries := [(0:ℚ), (3743036047/686089080:ℚ), (387282797/114348180:ℚ), (39066017/19058030:ℚ), (68725543/57174090:ℚ), (1681657/2485830:ℚ), (6862067/19058030:ℚ), (30428453/171522270:ℚ), (1513017/19058030:ℚ), (596037/19058030:ℚ), (294702457/137217816:ℚ), (46667975/17152227:ℚ), (38406689/15246424:ℚ), (57383296/28587045:ℚ), (24630926/17152227:ℚ), (1760180/1905803:ℚ), (213962/418347:ℚ), (3423392/17152227:ℚ), (0:ℚ), (0:ℚ), (34004347/68608908:ℚ), (42499847/45739272:ℚ), (10662587/9529015:ℚ), (18350956/17152227:ℚ), (4925869/5717409:ℚ), (3356990/5717409:ℚ), (5563012/17152227:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (455/4324:ℚ), (12376/48645:ℚ), (1547/4324:ℚ), (49504/139449:ℚ), (95914/418347:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (1001/48645:ℚ), (1547/25944:ℚ), (17017/185932:ℚ), (34034/418347:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (91/25944:ℚ), (1547/139449:ℚ), (17017/1115592:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (91/185932:ℚ), (1547/1115592:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (13/278898:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ)],
  xleft := (232335281/274435632:ℚ), xright := (1151999569/1372178160:ℚ),
  ys := [(15419109/7623212:ℚ), (10864553/5717409:ℚ), (81651401/45739272:ℚ), (383499197/228696360:ℚ), (46073983/29251860:ℚ), (6051153/4090504:ℚ), (4193817599/3018791952:ℚ), (357997513/274435632:ℚ), (2310755279/1886744970:ℚ), (361517731/314457495:ℚ), (90476499/83855332:ℚ), (23152307/22869636:ℚ), (10858385/11434818:ℚ), (67876719/76232120:ℚ), (415532161/457392720:ℚ), (2548853201/3018791952:ℚ), (4744799905/6037583904:ℚ), (22114800959/30187919520:ℚ), (62563133/91478544:ℚ), (9651736433/15093959760:ℚ), (7230174185/12075167808:ℚ), (6780263447/12075167808:ℚ), (7959592331/15093959760:ℚ), (2495342747/5031319920:ℚ), (15633283/33467760:ℚ), (120904021/274435632:ℚ), (1256021837/3018791952:ℚ), (395923669/1006263984:ℚ), (22493345783/60375839040:ℚ), (41247181/116781120:ℚ), (1012064849/3018791952:ℚ), (961762657/3018791952:ℚ), (3049970461/10062639840:ℚ), (8714426981/30187919520:ℚ), (4154202073/15093959760:ℚ), (72084979/274435632:ℚ), (91818269/365914176:ℚ), (14486701727/60375839040:ℚ), (3466271119/15093959760:ℚ), (70648079/321148080:ℚ), (28940803/137217816:ℚ), (101822465/503131992:ℚ), (2933396137/15093959760:ℚ), (563818115/3018791952:ℚ), (10844973307/60375839040:ℚ), (695836195/4025055936:ℚ), (45692543/274435632:ℚ), (220178591/1372178160:ℚ)]
}

theorem cut48_2_valid:validCut cut48_2:=by
  refine ⟨by decide,?_,?_,?_,?_⟩
  · unfold checkedFlow
    decide +kernel
  · decide +kernel
  · decide +kernel
  · intro i
    fin_cases i <;> decide +kernel

#print axioms cut48_2_valid

def cut48_3:CutData 48 := {
  cut := 13,
  threshold := [10, 8, 6, 5, 4, 3, 2, 1, 0, 0, 0, 0, 0, 0],
  height := 8, width := 10,
  entries := [(0:ℚ), (1485066233/274435632:ℚ), (118114181/34304454:ℚ), (195884761/91478544:ℚ), (689639/531852:ℚ), (52150339/68608908:ℚ), (9763729/22869636:ℚ), (15420547/68608908:ℚ), (7167727/68608908:ℚ), (320943/7623212:ℚ), (528231379/274435632:ℚ), (170021735/68608908:ℚ), (212499235/91478544:ℚ), (10662587/5717409:ℚ), (22938695/17152227:ℚ), (4925869/5717409:ℚ), (8392475/17152227:ℚ), (3973580/17152227:ℚ), (0:ℚ), (0:ℚ), (39/94:ℚ), (6825/8648:ℚ), (3094/3243:ℚ), (7735/8648:ℚ), (30940/46483:ℚ), (47957/139449:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (715/8648:ℚ), (2002/9729:ℚ), (7735/25944:ℚ), (85085/278898:ℚ), (85085/418347:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (143/9729:ℚ), (2275/51888:ℚ), (38675/557796:ℚ), (425425/6693552:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (39/17296:ℚ), (1365/185932:ℚ), (7735/743728:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (13/46483:ℚ), (455/557796:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (13/557796:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ)],
  xleft := (233802449/274435632:ℚ), xright := (1160025841/1372178160:ℚ),
  ys := [(13951941/7623212:ℚ), (3275103/1905803:ℚ), (24608835/15246424:ℚ), (346819997/228696360:ℚ), (1792894709/1257829980:ℚ), (674356811/503131992:ℚ), (3806485247/3018791952:ℚ), (325719817/274435632:ℚ), (2109019679/1886744970:ℚ), (331257391/314457495:ℚ), (249911033/251565996:ℚ), (21440611/22869636:ℚ), (10124801/11434818:ℚ), (72003129/76232120:ℚ), (400644721/457392720:ℚ), (57115547/70204464:ℚ), (5711549711/7546979880:ℚ), (74499027781/105657718320:ℚ), (1053307499/1600874520:ℚ), (18563452981/30187919520:ℚ), (3475297261/6037583904:ℚ), (2715082217/5031319920:ℚ), (1274633759/2515659960:ℚ), (2397159179/5031319920:ℚ), (1077409919/2401311780:ℚ), (406424471/960524712:ℚ), (1206282149/3018791952:ℚ), (11021523/29167072:ℚ), (10801550209/30187919520:ℚ), (116375237/343044540:ℚ), (324051425/1006263984:ℚ), (10779296501/35219239440:ℚ), (119261089/409526040:ℚ), (89086091/321148080:ℚ), (998155417/3773489940:ℚ), (138586835/548871264:ℚ), (220697257/914785440:ℚ), (3482739257/15093959760:ℚ), (1458605209/6603607395:ℚ), (2484494539/11739746480:ℚ), (1547071/7623212:ℚ), (122493733/628914990:ℚ), (2823701563/15093959760:ℚ), (5428430849/30187919520:ℚ), (5221797881/30187919520:ℚ), (586437521/3521923944:ℚ), (1540649377/9605247120:ℚ), (212152319/1372178160:ℚ)]
}

theorem cut48_3_valid:validCut cut48_3:=by
  refine ⟨by decide,?_,?_,?_,?_⟩
  · unfold checkedFlow
    decide +kernel
  · decide +kernel
  · decide +kernel
  · intro i
    fin_cases i <;> decide +kernel

#print axioms cut48_3_valid

def extCert48:List (ExtRow 48×ℚ) := [
  (.inl (.deficit 0), (1071475211801/1263227214096:ℚ)),
  (.inl (.orderedY 0 1), (124991216587/78951700881:ℚ)),
  (.inl (.deficit 1), (4952914815917002670495117/7108584295365201806277120:ℚ)),
  (.inl (.strong 1), (1076619521603101334819603/14217168590730403612554240:ℚ)),
  (.inl (.orderedY 1 2), (4890356953541/2526454428192:ℚ)),
  (.inl (.strong 2), (1071475211801/2526454428192:ℚ)),
  (.inl (.orderedY 2 3), (97908452053/52634467254:ℚ)),
  (.inl (.deficit 3), (1071475211801/1263227214096:ℚ)),
  (.inl (.orderedY 3 4), (1705076262199/1052689345080:ℚ)),
  (.inl (.deficit 4), (1071475211801/1263227214096:ℚ)),
  (.inl (.orderedY 4 5), (1399438033555/1057266255276:ℚ)),
  (.inl (.orderedX 5 6), (1071475211801/1263227214096:ℚ)),
  (.inl (.orderedY 5 6), (424026494323/2416608583488:ℚ)),
  (.inl (.strong 6), (3600689439007/7579363284576:ℚ)),
  (.inl (.orderedX 6 7), (2828161831799/3789681642288:ℚ)),
  (.inl (.strong 7), (2063592579007/3789681642288:ℚ)),
  (.inl (.orderedX 7 8), (159616859099/315806803524:ℚ)),
  (.inl (.strong 8), (287040570907/549229223520:ℚ)),
  (.inl (.orderedX 8 9), (54105003059/175448224180:ℚ)),
  (.inl (.strong 9), (138668433232913/277909987101120:ℚ)),
  (.inl (.orderedX 9 10), (4409000497585/27790998710112:ℚ)),
  (.inl (.strong 10), (342981560621759/722565966462912:ℚ)),
  (.inl (.orderedX 10 11), (472212645953/8210976891624:ℚ)),
  (.inl (.strong 11), (34516759533805/76635784321824:ℚ)),
  (.inl (.orderedX 11 12), (7242855331/1473765083112:ℚ)),
  (.inl (.strong 12), (7543783614593/17685180997344:ℚ)),
  (.inl (.deficit 13), (72389916891669737/85596276027144960:ℚ)),
  (.inl (.pair 14), (12167173490756201/485045564153821440:ℚ)),
  (.inl (.strong 14), (767950215115913657/1940182256615285760:ℚ)),
  (.inl (.deficit 15), (19412941849499847239/32013007234152215040:ℚ)),
  (.inl (.old 15), (3767741075052560987/48019510851228322560:ℚ)),
  (.inl (.pair 16), (13059987874775050986019/102185519091413870407680:ℚ)),
  (.inl (.strong 16), (29949696828594479877929/102185519091413870407680:ℚ)),
  (.inl (.pair 17), (183063017685464063876401/1055917030611276660879360:ℚ)),
  (.inl (.strong 17), (52274078183204217676879/211183406122255332175872:ℚ)),
  (.inl (.pair 18), (163245408015127439053/757835189433930617856:ℚ)),
  (.inl (.strong 18), (194657422338882404767/947293986792413272320:ℚ)),
  (.inl (.deficit 19), (307879689006072848647/923412625780839828480:ℚ)),
  (.inl (.pair 19), (1140081781944591964129/4485147039506936309760:ℚ)),
  (.inl (.mean 20), (99160466454898539535309/7060618139526030404075520:ℚ)),
  (.inl (.old 20), (389629347064665038460989/1412123627905206080815104:ℚ)),
  (.inl (.mean 21), (6156861367491021270458131/19063668976720282091003904:ℚ)),
  (.inl (.strong 21), (1150100052099551028367123/4433411389934949323489280:ℚ)),
  (.inl (.mean 22), (24521081121069703061369/224481609327322162303488:ℚ)),
  (.inl (.old 22), (716231087321255496751/2933122073092188531840:ℚ)),
  (.inl (.mean 23), (88127207094508879507247/581989357515279680046080:ℚ)),
  (.inl (.old 23), (70903968119936979159361/308112012802206889436160:ℚ)),
  (.inl (.mean 24), (2393641386537657947276717/12570970122330041088995328:ℚ)),
  (.inl (.old 24), (2408397642524711793878119/11092032460879448019701760:ℚ)),
  (.inl (.mean 25), (1294034706597857585771173/5714077328331836858634240:ℚ)),
  (.inl (.old 25), (41365331639606370897143/201673317470535418540032:ℚ)),
  (.inl (.mean 26), (64809393718263831048439/249424010363691291448320:ℚ)),
  (.inl (.old 26), (29030952094131670482623/149654406218214774868992:ℚ)),
  (.inl (.mean 27), (3187748676043577412191/10963692763239177646080:ℚ)),
  (.inl (.old 27), (2819340960183195842753/15349169868534848704512:ℚ)),
  (.inl (.mean 28), (98059782304230930695881/306983397370696974090240:ℚ)),
  (.inl (.old 28), (160357638235980987410647/920950192112090922270720:ℚ)),
  (.inl (.mean 29), (643833845074782168263/1860505438610284691456:ℚ)),
  (.inl (.old 29), (1976426442894452731729/11960392105351830159360:ℚ)),
  (.inl (.mean 30), (1771546374537363331693/4777656629039997373440:ℚ)),
  (.inl (.old 30), (10351224738529663720475/65931661480751963753472:ℚ)),
  (.inl (.mean 31), (95206698921280179000919/241749425429423867096064:ℚ)),
  (.inl (.old 31), (541485098770683532539859/3626241381441358006440960:ℚ)),
  (.inl (.mean 32), (446188462705945061976611/1074441890797439409315840:ℚ)),
  (.inl (.old 32), (458272509184796651396237/3223325672392318227947520:ℚ)),
  (.inl (.mean 33), (66812106735300703453643/153491698685348487045120:ℚ)),
  (.inl (.old 33), (62396603534805255599621/460475096056045461135360:ℚ)),
  (.inl (.mean 34), (42969135291573549782721/94653214189298233677824:ℚ)),
  (.inl (.old 34), (550643540624876874501877/4259394638518420515502080:ℚ)),
  (.inl (.mean 35), (14376150749122723555960891/30494796397508691806638080:ℚ)),
  (.inl (.old 35), (17317848956628435873785957/140276063428539982310535168:ℚ)),
  (.inl (.mean 36), (67470761844938615191597/182466334854293950107648:ℚ)),
  (.inl (.pair 36), (95077118229285912967603/402847752275713915822080:ℚ)),
  (.inl (.mean 37), (24525714126783963194061661/62854850611650205444976640:ℚ)),
  (.inl (.pair 37), (1234141422992366392967389/5465639183621756995215360:ℚ)),
  (.inl (.mean 38), (43955588215742560163180093/107377036461569100968501760:ℚ)),
  (.inl (.pair 38), (5804247520323554977127363/26844259115392275242125440:ℚ)),
  (.inl (.mean 39), (412991621664615934258321099/966393328154121908716515840:ℚ)),
  (.inl (.pair 39), (200257246870181532781734937/966393328154121908716515840:ℚ)),
  (.inl (.mean 40), (224918531696967356588887/506260972084345435964160:ℚ)),
  (.inl (.pair 40), (4735293413520087496093/23824045745145667574784:ℚ)),
  (.inl (.mean 41), (359538987547617517963/781266932228928141920:ℚ)),
  (.inl (.pair 41), (841774456822287248509/4411860323175123624960:ℚ)),
  (.inl (.mean 42), (8205768401824718959229/17267816102101704792576:ℚ)),
  (.inl (.pair 42), (11352603126904952357/61936212704812427520:ℚ)),
  (.inl (.mean 43), (67018598519048549243131/136951644947703175941120:ℚ)),
  (.inl (.pair 43), (6895251335894501292869/39129041413629478840320:ℚ)),
  (.inl (.mean 44), (30201631338926741953049279/60076121583725793179504640:ℚ)),
  (.inl (.pair 44), (20370212313515936951573929/120152243167451586359009280:ℚ)),
  (.inl (.mean 45), (130267916219074973516263/252774705120865889955840:ℚ)),
  (.inl (.pair 45), (16503367936361172677917/101109882048346355982336:ℚ)),
  (.inl (.mean 46), (354488763105893805827/672273151917196515840:ℚ)),
  (.inl (.pair 46), (105714070442905273823/672273151917196515840:ℚ)),
  (.inl (.mean 47), (3657509471703691361/6790637898153500160:ℚ)),
  (.inl (.pair 47), (1029411445924438933/6790637898153500160:ℚ)),
  (.inr (some cut48_0), (69248950971611/127476693362304:ℚ)),
  (.inr (some cut48_1), (70800697235/1183470628032:ℚ)),
  (.inr (some cut48_2), (10593751204535/127476693362304:ℚ)),
  (.inr (some cut48_3), (1795219311461/5720108035488:ℚ))]

theorem extCert48_valid:extCertValid extCert48:=by
  unfold extCert48
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨cut48_0_valid,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨cut48_1_valid,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨cut48_2_valid,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨cut48_3_valid,by decide +kernel⟩
  exact ext_valid_nil

theorem extCert48_eq:∀ k,extVector extCert48 k=target (136406443475/20632711163568:ℚ) k:=by
  intro k
  rw [←targetFast_eq]
  rcases k with k|⟨k|⟨k|k⟩⟩ <;> fin_cases k <;> decide +kernel

theorem strong_active_48_sorted {F:ℝ→ℝ}{c:Fin 48→NNReal}{B:ℝ}
    (M:Recurrences F c B univ)(hF:StageShape F)(muB:F 0≤B)
    (bounds:∀ i∈(univ:Finset (Fin 48)),(c i:ℝ)≤B)
    (act:∀ i:Fin 48, B≤F (c i))(sorted:Antitone c):
    20496304720093*M.RB univ≤20632711163568*M.HB univ:=by
  have H:=extended_sorted_bound (by decide : 0<48) (136406443475/20632711163568:ℚ) extCert48 extCert48_valid extCert48_eq M hF muB bounds act sorted
  norm_num at H
  linarith only [H]

#print axioms extCert48_valid
#print axioms extCert48_eq
#print axioms strong_active_48_sorted
end
end StrongAverage
end HeterogeneousSure
end OrderValue
