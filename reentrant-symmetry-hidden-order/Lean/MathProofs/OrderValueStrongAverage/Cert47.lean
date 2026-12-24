import MathProofs.OrderValueStrongAverage.ExtendedCertificate
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def cut47_0:CutData 47 := {
  cut := 13,
  threshold := [9, 8, 6, 5, 4, 3, 2, 1, 0, 0, 0, 0, 0, 0],
  height := 8, width := 9,
  entries := [(0:ℚ), (151973506/28587045:ℚ), (6362182/1905803:ℚ), (58373104/28587045:ℚ), (2304044/1905803:ℚ), (6530584/9529015:ℚ), (24269404/66703105:ℚ), (978112/5717409:ℚ), (550188/9529015:ℚ), (56144101/28587045:ℚ), (71721572/28587045:ℚ), (22223981/9529015:ℚ), (17683536/9529015:ℚ), (7536100/5717409:ℚ), (56068584/66703105:ℚ), (13510172/28587045:ℚ), (6357728/28587045:ℚ), (0:ℚ), (468/1081:ℚ), (884/1081:ℚ), (5304/5405:ℚ), (42432/46483:ℚ), (219232/325381:ℚ), (657696/1905803:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (286/3243:ℚ), (3536/16215:ℚ), (14586/46483:ℚ), (311168/976143:ℚ), (1205776/5717409:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (52/3243:ℚ), (2210/46483:ℚ), (24310/325381:ℚ), (388960/5717409:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (117/46483:ℚ), (2652/325381:ℚ), (21879/1905803:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (104/325381:ℚ), (1768/1905803:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (52/1905803:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ)],
  xleft := (24268268/28587045:ℚ), xright := (24117236/28587045:ℚ),
  ys := [(17764164/9529015:ℚ), (16653474/9529015:ℚ), (3123366/1905803:ℚ), (161147188/104819165:ℚ), (6575108/4557355:ℚ), (993870403/733734155:ℚ), (254609629/200109315:ℚ), (6836936/5717409:ℚ), (353622584/314457495:ℚ), (110922164/104819165:ℚ), (104453804/104819165:ℚ), (218264/232415:ℚ), (11816216/13340621:ℚ), (59294471/66703105:ℚ), (17355969/20963833:ℚ), (242736518/314457495:ℚ), (226585583/314457495:ℚ), (19251022/28587045:ℚ), (12008983/19058030:ℚ), (259897045/440240493:ℚ), (2437986461/4402404930:ℚ), (54520973/104819165:ℚ), (4661294/9529015:ℚ), (9656476/20963833:ℚ), (2483066/5717409:ℚ), (25785112/62891499:ℚ), (341213135/880480986:ℚ), (269094993/733734155:ℚ), (19867811/57174090:ℚ), (1884715/5717409:ℚ), (32815767/104819165:ℚ), (1356554/4557355:ℚ), (29697559/104819165:ℚ), (54021022/200109315:ℚ), (226712993/880480986:ℚ), (7027777/28587045:ℚ), (49252573/209638330:ℚ), (70669667/314457495:ℚ), (67660564/314457495:ℚ), (9584/46483:ℚ), (280636/1419215:ℚ), (139260372/733734155:ℚ), (114660409/628914990:ℚ), (55111697/314457495:ℚ), (1927915/11434818:ℚ), (17013043/104819165:ℚ), (4469809/28587045:ℚ)]
}

theorem cut47_0_valid:validCut cut47_0:=by
  refine ⟨by decide,?_,?_,?_,?_⟩
  · unfold checkedFlow
    decide +kernel
  · decide +kernel
  · decide +kernel
  · intro i
    fin_cases i <;> decide +kernel

#print axioms cut47_0_valid

def cut47_1:CutData 47 := {
  cut := 12,
  threshold := [9, 8, 6, 5, 4, 3, 2, 1, 0, 0, 0, 0, 0],
  height := 8, width := 9,
  entries := [(0:ℚ), (31515211/5717409:ℚ), (20410030/5717409:ℚ), (12883739/5717409:ℚ), (2625004/1905803:ℚ), (4608088/5717409:ℚ), (841092/1905803:ℚ), (1222640/5717409:ℚ), (427924/5717409:ℚ), (3467248/1905803:ℚ), (4565024/1905803:ℚ), (4379336/1905803:ℚ), (3601280/1905803:ℚ), (2647580/1905803:ℚ), (1749640/1905803:ℚ), (44268/82861:ℚ), (489056/1905803:ℚ), (0:ℚ), (396/1081:ℚ), (770/1081:ℚ), (952/1081:ℚ), (39270/46483:ℚ), (29920/46483:ℚ), (649264/1905803:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (220/3243:ℚ), (560/3243:ℚ), (11900/46483:ℚ), (37400/139449:ℚ), (1047200/5717409:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (12/1081:ℚ), (1575/46483:ℚ), (2550/46483:ℚ), (98175/1905803:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (72/46483:ℚ), (240/46483:ℚ), (14280/1905803:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (8/46483:ℚ), (980/1905803:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (24/1905803:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ)],
  xleft := (4850597/5717409:ℚ), xright := (24084872/28587045:ℚ),
  ys := [(3589512/1905803:ℚ), (3367374/1905803:ℚ), (15800226/9529015:ℚ), (163164544/104819165:ℚ), (30648968/20963833:ℚ), (201598379/146746831:ℚ), (51692189/40021863:ℚ), (34734868/28587045:ℚ), (359674652/314457495:ℚ), (22587904/20963833:ℚ), (21294232/20963833:ℚ), (1826444/1905803:ℚ), (1566248/1626905:ℚ), (59747567/66703105:ℚ), (87448701/104819165:ℚ), (10635727/13672065:ℚ), (145318132/200109315:ℚ), (271633367/400218630:ℚ), (6051924/9529015:ℚ), (63892151/107375730:ℚ), (111698756/200109315:ℚ), (54955356/104819165:ℚ), (4698473/9529015:ℚ), (30970294/66703105:ℚ), (17520080/40021863:ℚ), (51981029/125782998:ℚ), (171963178/440240493:ℚ), (9862897/26681242:ℚ), (2002496/5717409:ℚ), (9497861/28587045:ℚ), (231514303/733734155:ℚ), (20010293/66703105:ℚ), (29928772/104819165:ℚ), (108879251/400218630:ℚ), (51922984/200109315:ℚ), (329381/1329630:ℚ), (24814228/104819165:ℚ), (498443054/2201202465:ℚ), (1886167/8700405:ℚ), (1979476/9529015:ℚ), (13288424/66703105:ℚ), (280590273/1467468310:ℚ), (5250358/28587045:ℚ), (111033799/628914990:ℚ), (33985288/200109315:ℚ), (10905267/66703105:ℚ), (4502173/28587045:ℚ)]
}

theorem cut47_1_valid:validCut cut47_1:=by
  refine ⟨by decide,?_,?_,?_,?_⟩
  · unfold checkedFlow
    decide +kernel
  · decide +kernel
  · decide +kernel
  · intro i
    fin_cases i <;> decide +kernel

#print axioms cut47_1_valid

def cut47_2:CutData 47 := {
  cut := 13,
  threshold := [10, 8, 7, 5, 4, 3, 2, 1, 0, 0, 0, 0, 0, 0],
  height := 8, width := 10,
  entries := [(0:ℚ), (6966362/1242915:ℚ), (237164654/66703105:ℚ), (88031168/40021863:ℚ), (17595476/13340621:ℚ), (440572/580027:ℚ), (27631664/66703105:ℚ), (5990936/28587045:ℚ), (183396/1905803:ℚ), (366792/9529015:ℚ), (58528249/28587045:ℚ), (106132156/40021863:ℚ), (167488607/66703105:ℚ), (136500208/66703105:ℚ), (59905144/40021863:ℚ), (9372168/9529015:ℚ), (3178864/5717409:ℚ), (6357728/28587045:ℚ), (0:ℚ), (0:ℚ), (29672656/66703105:ℚ), (56931368/66703105:ℚ), (14044992/13340621:ℚ), (13767416/13340621:ℚ), (11372660/13340621:ℚ), (246636/414305:ℚ), (3178864/9529015:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (286/3243:ℚ), (3536/16215:ℚ), (14586/46483:ℚ), (311168/976143:ℚ), (1205776/5717409:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (52/3243:ℚ), (2210/46483:ℚ), (24310/325381:ℚ), (388960/5717409:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (117/46483:ℚ), (2652/325381:ℚ), (21879/1905803:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (104/325381:ℚ), (1768/1905803:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (52/1905803:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ)],
  xleft := (24084872/28587045:ℚ), xright := (1038022/1242915:ℚ),
  ys := [(19964916/9529015:ℚ), (18731962/9529015:ℚ), (17573054/9529015:ℚ), (181320748/104819165:ℚ), (34011228/20963833:ℚ), (1116256667/733734155:ℚ), (285420157/200109315:ℚ), (38219392/28587045:ℚ), (393969704/314457495:ℚ), (24605260/20963833:ℚ), (115213036/104819165:ℚ), (9804672/9529015:ℚ), (1566248/1626905:ℚ), (13127563/13340621:ℚ), (95604429/104819165:ℚ), (53251411/62891499:ℚ), (157539196/200109315:ℚ), (586834159/800437260:ℚ), (1133237/1657220:ℚ), (2812333369/4402404930:ℚ), (71764639/120065589:ℚ), (13738365997/24527684610:ℚ), (1432652317/2725298290:ℚ), (614752538/1244157915:ℚ), (241991332/520284219:ℚ), (1433870989/3270357948:ℚ), (728828927/1760961972:ℚ), (156574861/400218630:ℚ), (10585561/28587045:ℚ), (30095942/85761135:ℚ), (439780960/1320721479:ℚ), (490713/1551235:ℚ), (94609772/314457495:ℚ), (840772923/2934936620:ℚ), (31254612317/114462528180:ℚ), (12909851/49550878:ℚ), (1017247301/4087947435:ℚ), (2723031995/11446252818:ℚ), (710642819/3121705314:ℚ), (18698536/85761135:ℚ), (2788204/13340621:ℚ), (25586531/127605940:ℚ), (22014547/114348180:ℚ), (116345149/628914990:ℚ), (391576337/2201202465:ℚ), (25121091/146746831:ℚ), (204893/1242915:ℚ)]
}

theorem cut47_2_valid:validCut cut47_2:=by
  refine ⟨by decide,?_,?_,?_,?_⟩
  · unfold checkedFlow
    decide +kernel
  · decide +kernel
  · decide +kernel
  · intro i
    fin_cases i <;> decide +kernel

#print axioms cut47_2_valid

def cut47_3:CutData 47 := {
  cut := 14,
  threshold := [10, 8, 7, 5, 4, 3, 2, 1, 0, 0, 0, 0, 0, 0, 0],
  height := 8, width := 10,
  entries := [(0:ℚ), (10280203/1905803:ℚ), (154204/46483:ℚ), (56836516/28587045:ℚ), (10995576/9529015:ℚ), (266104/414305:ℚ), (643684/1905803:ℚ), (312852/1905803:ℚ), (690432/9529015:ℚ), (53940/1905803:ℚ), (62577326/28587045:ℚ), (5239444/1905803:ℚ), (24035984/9529015:ℚ), (3794896/1905803:ℚ), (2689064/1905803:ℚ), (8565672/9529015:ℚ), (2819264/5717409:ℚ), (1812384/9529015:ℚ), (0:ℚ), (0:ℚ), (14766206/28587045:ℚ), (9151051/9529015:ℚ), (10922184/9529015:ℚ), (6206200/5717409:ℚ), (1649076/1905803:ℚ), (5563012/9529015:ℚ), (9162608/28587045:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (364/3243:ℚ), (1456/5405:ℚ), (17472/46483:ℚ), (51584/139449:ℚ), (451360/1905803:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (364/16215:ℚ), (3003/46483:ℚ), (4576/46483:ℚ), (496496/5717409:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (182/46483:ℚ), (572/46483:ℚ), (32032/1905803:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (26/46483:ℚ), (3003/1905803:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (104/1905803:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ)],
  xleft := (24117236/28587045:ℚ), xright := (52611296/62891499:ℚ),
  ys := [(19576548/9529015:ℚ), (3673034/1905803:ℚ), (17227838/9529015:ℚ), (177760708/104819165:ℚ), (166733436/104819165:ℚ), (1094659091/733734155:ℚ), (55996601/40021863:ℚ), (37507384/28587045:ℚ), (386849624/314457495:ℚ), (120890276/104819165:ℚ), (113314348/104819165:ℚ), (1930728/1905803:ℚ), (63309976/66703105:ℚ), (59294471/66703105:ℚ), (2203539/2437655:ℚ), (6137081/7312965:ℚ), (490749163/628914990:ℚ), (207739831/285870450:ℚ), (64590113/95290150:ℚ), (67994579/107375730:ℚ), (1043388365/1760961972:ℚ), (5447668507/9811073844:ℚ), (31955770772/61319211525:ℚ), (3337444862/6813245725:ℚ), (1884984883/4087947435:ℚ), (592310527/1362649145:ℚ), (23483665417/57231264090:ℚ), (8537823157/22012024650:ℚ), (209899363/571740900:ℚ), (846487/2432940:ℚ), (311446607/943372485:ℚ), (295877371/943372485:ℚ), (312677327/1048191650:ℚ), (2084026531/7337341550:ℚ), (15494279267/57231264090:ℚ), (2112005821/8175894870:ℚ), (4034401751/16351789740:ℚ), (6428338887/27252982900:ℚ), (4613524766/20439737175:ℚ), (241019344/1114894755:ℚ), (2646934/12772935:ℚ), (145876806/733734155:ℚ), (600278291/3144574950:ℚ), (576808679/3144574950:ℚ), (221868329/1257829980:ℚ), (14233801/83855332:ℚ), (10280203/62891499:ℚ)]
}

theorem cut47_3_valid:validCut cut47_3:=by
  refine ⟨by decide,?_,?_,?_,?_⟩
  · unfold checkedFlow
    decide +kernel
  · decide +kernel
  · decide +kernel
  · intro i
    fin_cases i <;> decide +kernel

#print axioms cut47_3_valid

def cut47_4:CutData 47 := {
  cut := 13,
  threshold := [9, 8, 7, 5, 4, 3, 2, 1, 0, 0, 0, 0, 0, 0],
  height := 8, width := 9,
  entries := [(0:ℚ), (31825190/5717409:ℚ), (46919422/13340621:ℚ), (432453208/200109315:ℚ), (85409836/66703105:ℚ), (48098236/66703105:ℚ), (122264/325381:ℚ), (978112/5717409:ℚ), (550188/9529015:ℚ), (58528249/28587045:ℚ), (106132156/40021863:ℚ), (167488607/66703105:ℚ), (136500208/66703105:ℚ), (59905144/40021863:ℚ), (9372168/9529015:ℚ), (3178864/5717409:ℚ), (6357728/28587045:ℚ), (0:ℚ), (29672656/66703105:ℚ), (56931368/66703105:ℚ), (14044992/13340621:ℚ), (13767416/13340621:ℚ), (11372660/13340621:ℚ), (246636/414305:ℚ), (3178864/9529015:ℚ), (0:ℚ), (0:ℚ), (286/3243:ℚ), (3536/16215:ℚ), (14586/46483:ℚ), (311168/976143:ℚ), (1205776/5717409:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (52/3243:ℚ), (2210/46483:ℚ), (24310/325381:ℚ), (388960/5717409:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (117/46483:ℚ), (2652/325381:ℚ), (21879/1905803:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (104/325381:ℚ), (1768/1905803:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (52/1905803:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ)],
  xleft := (24084872/28587045:ℚ), xright := (4781374/5717409:ℚ),
  ys := [(19964916/9529015:ℚ), (18731962/9529015:ℚ), (17573054/9529015:ℚ), (181320748/104819165:ℚ), (34011228/20963833:ℚ), (1116256667/733734155:ℚ), (285420157/200109315:ℚ), (38219392/28587045:ℚ), (393969704/314457495:ℚ), (24605260/20963833:ℚ), (115213036/104819165:ℚ), (9804672/9529015:ℚ), (1566248/1626905:ℚ), (12447919/13340621:ℚ), (91127409/104819165:ℚ), (101996135/125782998:ℚ), (60607327/80043726:ℚ), (566576383/800437260:ℚ), (25251211/38116060:ℚ), (5465841533/8804809860:ℚ), (93236239/160087452:ℚ), (997295/1822942:ℚ), (1961183/3811606:ℚ), (32318581/66703105:ℚ), (18282479/40021863:ℚ), (108480913/251565996:ℚ), (717698143/1760961972:ℚ), (102898319/266812420:ℚ), (41778559/114348180:ℚ), (9906434/28587045:ℚ), (48287188/146746831:ℚ), (8345723/26681242:ℚ), (62400887/209638330:ℚ), (226967779/800437260:ℚ), (216432619/800437260:ℚ), (5902577/22869636:ℚ), (20678325/83855332:ℚ), (1038195343/4402404930:ℚ), (18067997/80043726:ℚ), (2060634/9529015:ℚ), (2766070/13340621:ℚ), (116789073/586987324:ℚ), (21848899/114348180:ℚ), (230982053/1257829980:ℚ), (6146531/34801620:ℚ), (2267717/13340621:ℚ), (936035/5717409:ℚ)]
}

theorem cut47_4_valid:validCut cut47_4:=by
  refine ⟨by decide,?_,?_,?_,?_⟩
  · unfold checkedFlow
    decide +kernel
  · decide +kernel
  · decide +kernel
  · intro i
    fin_cases i <;> decide +kernel

#print axioms cut47_4_valid

def extCert47:List (ExtRow 47×ℚ) := [
  (.inl (.deficit 0), (397276944666323/469386374707887:ℚ)),
  (.inl (.orderedY 0 1), (717777127083067/469386374707887:ℚ)),
  (.inl (.deficit 1), (397276944666323/469386374707887:ℚ)),
  (.inl (.orderedY 1 2), (9606379831403920/5163250121786757:ℚ)),
  (.inl (.deficit 2), (397276944666323/469386374707887:ℚ)),
  (.inl (.orderedY 2 3), (15299769826838517/8605416869644595:ℚ)),
  (.inl (.deficit 3), (397276944666323/469386374707887:ℚ)),
  (.inl (.orderedY 3 4), (2646933695325372/1721083373928919:ℚ)),
  (.inl (.orderedX 4 5), (397276944666323/469386374707887:ℚ)),
  (.inl (.orderedY 4 5), (689232862254644/1721083373928919:ℚ)),
  (.inl (.strong 5), (81077054432167/219712771139862:ℚ)),
  (.inl (.orderedX 5 6), (234736724968917/245869053418417:ℚ)),
  (.inl (.deficit 6), (313112325712076758128023414149/3925613569749970286370961396800:ℚ)),
  (.inl (.strong 6), (44665084516632100829729873460361/86363498534499346300161150729600:ℚ)),
  (.inl (.orderedX 6 7), (1520175812265355/2212821480765753:ℚ)),
  (.inl (.strong 7), (41687793503927086/77448751826801355:ℚ)),
  (.inl (.orderedX 7 8), (11793754097125516/25816250608933785:ℚ)),
  (.inl (.strong 8), (57680051108438/111758660644735:ℚ)),
  (.inl (.orderedX 8 9), (466386829444995/1721083373928919:ℚ)),
  (.inl (.strong 9), (2542554775064404/5163250121786757:ℚ)),
  (.inl (.orderedX 9 10), (62190666321430/469386374707887:ℚ)),
  (.inl (.strong 10), (4676811895864/9986944142721:ℚ)),
  (.inl (.orderedX 10 11), (19847292776537/469386374707887:ℚ)),
  (.inl (.strong 11), (261028934570/587467302513:ℚ)),
  (.inl (.strong 12), (992701754839988/2346931873539435:ℚ)),
  (.inl (.strong 13), (417077169617597231/991921729690390128:ℚ)),
  (.inl (.pair 14), (11424027603953617/227315396387381071:ℚ)),
  (.inl (.strong 14), (2883917883737268113/7793670733281636720:ℚ)),
  (.inl (.pair 15), (66389500938961014799/654668341595657484480:ℚ)),
  (.inl (.strong 15), (208760800794355923653/654668341595657484480:ℚ)),
  (.inl (.pair 16), (36512198658614332325359/245381597490808709864640:ℚ)),
  (.inl (.strong 16), (732810508801708081658647/2699197572398895808511040:ℚ)),
  (.inl (.deficit 17), (85344735643113375543119/187444275861034431146600:ℚ)),
  (.inl (.pair 17), (54162770564171815971577/281166413791551646719900:ℚ)),
  (.inl (.deficit 18), (275346599246280050768689/735683548868120098184400:ℚ)),
  (.inl (.pair 18), (343053703899349768402181/1471367097736240196368800:ℚ)),
  (.inl (.deficit 19), (1233553641771890910649093/4119827873661472549832640:ℚ)),
  (.inl (.pair 19), (202680732349421461518889/749059613392995009060480:ℚ)),
  (.inl (.pair 20), (520458296696486307446574521/1705608739695849635630712960:ℚ)),
  (.inl (.strong 20), (196391334709927778936297983/1705608739695849635630712960:ℚ)),
  (.inl (.mean 21), (65989847996048365627531/773518702809909131805312:ℚ)),
  (.inl (.old 21), (20447486475897484548524431/81219463795040458839557760:ℚ)),
  (.inl (.mean 22), (7433601239132178462108539/57383316811713367658383200:ℚ)),
  (.inl (.old 22), (2400095435660408672542313/10126467672655300175008800:ℚ)),
  (.inl (.mean 23), (45635951632229379933439013/267788811787995715739121600:ℚ)),
  (.inl (.old 23), (10556574041928227896750451/47256849139058067483374400:ℚ)),
  (.inl (.mean 24), (1530721853034330317861/7351786184982723836352:ℚ)),
  (.inl (.old 24), (64266097475610539791313/304882897671342370860480:ℚ)),
  (.inl (.mean 25), (16849440127655275211377/382555445411422451055888:ℚ)),
  (.inl (.pair 25), (354241708333029796277/889456976078638574880:ℚ)),
  (.inl (.mean 26), (3503270660924391410996951/40168321768199357360868240:ℚ)),
  (.inl (.pair 26), (30261385890826996715732551/80336643536398714721736480:ℚ)),
  (.inl (.mean 27), (121629215289811800168393/398051002286132613510400:ℚ)),
  (.inl (.old 27), (14694528795773165704093363/82396557473229450996652800:ℚ)),
  (.inl (.mean 28), (3924385257088878584905877/11770936781889921570950400:ℚ)),
  (.inl (.old 28), (542729053931018047438913/3210255485969978610259200:ℚ)),
  (.inl (.mean 29), (1268584311397261375892519/3531281034566976471285120:ℚ)),
  (.inl (.old 29), (154521558518341977829787/963076645790993583077760:ℚ)),
  (.inl (.mean 30), (197374132195105437328387/514978484207684068729080:ℚ)),
  (.inl (.old 30), (117753040003417718045611/772467726311526103093620:ℚ)),
  (.inl (.mean 31), (117959913834436195542469/290811379317280415282304:ℚ)),
  (.inl (.old 31), (10751657509766085303031367/74156901725906505896987520:ℚ)),
  (.inl (.mean 32), (358552303577605662547967/840781198706422969353600:ℚ)),
  (.inl (.old 32), (2437336300121798915531191/17656405172834882356425600:ℚ)),
  (.inl (.mean 33), (510260638479573747795257/1144396631572631263842400:ℚ)),
  (.inl (.old 33), (33050882095306127953129/251209016686675155477600:ℚ)),
  (.inl (.mean 34), (70731804034157448654244957/152433631325474484343807680:ℚ)),
  (.inl (.old 34), (28402146846915907905967/226274564065523727378240:ℚ)),
  (.inl (.mean 35), (10348141772393902683354027697/21514918249938398647383141120:ℚ)),
  (.inl (.old 35), (7736851413039412252334231279/64544754749815195942149423360:ℚ)),
  (.inl (.mean 36), (177766889562483061181204323/290742138512681062802474880:ℚ)),
  (.inl (.strong 36), (147727073704367723625551/1289322122007454823957760:ℚ)),
  (.inl (.mean 37), (161516930110730951873509649/401683217681993573608682400:ℚ)),
  (.inl (.pair 37), (176129635406782929393785371/803366435363987147217364800:ℚ)),
  (.inl (.mean 38), (1416277967079378466332892447/2245774353403873161539451600:ℚ)),
  (.inl (.strong 38), (5186206141453940568276826813/49407035774885209553867935200:ℚ)),
  (.inl (.mean 39), (415685674848793237166843/948675802129132287900690:ℚ)),
  (.inl (.pair 39), (8165807278201802083273/40585061053652718198960:ℚ)),
  (.inl (.mean 40), (206996922465545189330033/319641817784079766797360:ℚ)),
  (.inl (.strong 40), (65975772381859680287/683725813441881854112:ℚ)),
  (.inl (.mean 41), (1349904455248912218614467/2059913936830736274916320:ℚ)),
  (.inl (.strong 41), (22448023150520663239057/242342816097733679401920:ℚ)),
  (.inl (.mean 42), (32412221166153300913489/66880322624374554380400:ℚ)),
  (.inl (.pair 42), (2200553532083558900189/12364429392741514255200:ℚ)),
  (.inl (.mean 43), (1163142959964355138261253/2333892637788518932171200:ℚ)),
  (.inl (.pair 43), (798678691394194632901507/4667785275577037864342400:ℚ)),
  (.inl (.mean 44), (7138821248359786020548423/13960921415134958703351360:ℚ)),
  (.inl (.pair 44), (10112166185486985743295391/61428054226593818294745984:ℚ)),
  (.inl (.mean 45), (56388379713296025453389/107692942192485656196960:ℚ)),
  (.inl (.pair 45), (34136069556965247297319/215385884384971312393920:ℚ)),
  (.inl (.mean 46), (2085590575261619539/3896835366640818360:ℚ)),
  (.inl (.pair 46), (4165028892139204049/27277847566485728520:ℚ)),
  (.inr (some cut47_0), (152981249388883/289656412418672:ℚ)),
  (.inr (some cut47_1), (75477973203/1061669066843:ℚ)),
  (.inr (some cut47_2), (115787082237635/2807439074211744:ℚ)),
  (.inr (some cut47_3), (4284960723829/82571737476816:ℚ)),
  (.inr (some cut47_4), (13722133495685991/44607087512475488:ℚ))]

theorem extCert47_valid:extCertValid extCert47:=by
  unfold extCert47
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨cut47_0_valid,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨cut47_1_valid,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨cut47_2_valid,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨cut47_3_valid,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨cut47_4_valid,by decide +kernel⟩
  exact ext_valid_nil

theorem extCert47_eq:∀ k,extVector extCert47 k=target (5652554890/839689400193:ℚ) k:=by
  intro k
  rw [←targetFast_eq]
  rcases k with k|⟨k|⟨k|k⟩⟩ <;> fin_cases k <;> decide +kernel

theorem strong_active_47_sorted {F:ℝ→ℝ}{c:Fin 47→NNReal}{B:ℝ}
    (M:Recurrences F c B univ)(hF:StageShape F)(muB:F 0≤B)
    (bounds:∀ i∈(univ:Finset (Fin 47)),(c i:ℝ)≤B)
    (act:∀ i:Fin 47, B≤F (c i))(sorted:Antitone c):
    834036845303*M.RB univ≤839689400193*M.HB univ:=by
  have H:=extended_sorted_bound (by decide : 0<47) (5652554890/839689400193:ℚ) extCert47 extCert47_valid extCert47_eq M hF muB bounds act sorted
  norm_num at H
  linarith only [H]

#print axioms extCert47_valid
#print axioms extCert47_eq
#print axioms strong_active_47_sorted
end
end StrongAverage
end HeterogeneousSure
end OrderValue
