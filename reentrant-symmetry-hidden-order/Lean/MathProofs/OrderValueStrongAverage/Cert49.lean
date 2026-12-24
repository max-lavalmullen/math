import MathProofs.OrderValueStrongAverage.ExtendedCertificate
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def cut49_0:CutData 49 := {
  cut := 14,
  threshold := [9, 8, 7, 5, 4, 3, 2, 1, 0, 0, 0, 0, 0, 0, 0],
  height := 8, width := 9,
  entries := [(0:ℚ), (5349745/976143:ℚ), (40060075/11713716:ℚ), (5403535/2603048:ℚ), (395420/325381:ℚ), (1980466/2928429:ℚ), (2635/7567:ℚ), (152830/976143:ℚ), (152830/2928429:ℚ), (2057686/976143:ℚ), (15769925/5856858:ℚ), (9817585/3904572:ℚ), (657730/325381:ℚ), (4273120/2928429:ℚ), (924358/976143:ℚ), (73780/139449:ℚ), (611320/2928429:ℚ), (0:ℚ), (5575531/11713716:ℚ), (7023965/7809144:ℚ), (1066325/976143:ℚ), (12346165/11713716:ℚ), (836485/976143:ℚ), (27404/46483:ℚ), (137020/418347:ℚ), (0:ℚ), (0:ℚ), (65/658:ℚ), (260/1081:ℚ), (1105/3243:ℚ), (1105/3243:ℚ), (30940/139449:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (143/7567:ℚ), (715/12972:ℚ), (1105/12972:ℚ), (85085/1115592:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (143/45402:ℚ), (65/6486:ℚ), (7735/557796:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (13/30268:ℚ), (455/371864:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (13/325381:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ)],
  xleft := (5804158/6833001:ℚ), xright := (5763052/6833001:ℚ),
  ys := [(4536972/2277667:ℚ), (51220115/27332004:ℚ), (48183487/27332004:ℚ), (3776912/2277667:ℚ), (3044869/1952286:ℚ), (38346317/26143656:ℚ), (829336195/601304088:ℚ), (129956181/100217348:ℚ), (183245633/150326022:ℚ), (57408049/50108674:ℚ), (161828111/150326022:ℚ), (987130/976143:ℚ), (2162977/2277667:ℚ), (48730231/54664008:ℚ), (47468903/54664008:ℚ), (22187581/27332004:ℚ), (57095755/75163011:ℚ), (71309675/100217348:ℚ), (133733927/200434696:ℚ), (1129835255/1803912264:ℚ), (132718877/225489033:ℚ), (332960135/601304088:ℚ), (104532119/200434696:ℚ), (36961579/75163011:ℚ), (34890854/75163011:ℚ), (999193/2277667:ℚ), (22688215/54664008:ℚ), (11256339/28633528:ℚ), (84052228/225489033:ℚ), (638280847/1803912264:ℚ), (202174397/601304088:ℚ), (96158065/300652044:ℚ), (7630239/25054337:ℚ), (87274367/300652044:ℚ), (166535461/601304088:ℚ), (159040657/601304088:ℚ), (575845/2277667:ℚ), (39666859/163992024:ℚ), (8526895/36814536:ℚ), (33368567/150326022:ℚ), (16002704/75163011:ℚ), (30722185/150326022:ℚ), (16864555/85900584:ℚ), (16212773/85900584:ℚ), (649890/3579191:ℚ), (35036699/200434696:ℚ), (303775655/1803912264:ℚ), (13310683/81996012:ℚ), (1069949/6833001:ℚ)]
}

theorem cut49_0_valid:validCut cut49_0:=by
  refine ⟨by decide,?_,?_,?_,?_⟩
  · unfold checkedFlow
    decide +kernel
  · decide +kernel
  · decide +kernel
  · intro i
    fin_cases i <;> decide +kernel

#print axioms cut49_0_valid

def cut49_1:CutData 49 := {
  cut := 13,
  threshold := [10, 8, 7, 5, 4, 3, 2, 1, 0, 0, 0, 0, 0, 0],
  height := 8, width := 10,
  entries := [(0:ℚ), (534064840/93384347:ℚ), (688832325/186768694:ℚ), (433550745/186768694:ℚ), (132371809/93384347:ℚ), (77729100/93384347:ℚ), (6185926/13340621:ℚ), (3204160/13340621:ℚ), (458490/4060189:ℚ), (611320/13340621:ℚ), (4490291/2277667:ℚ), (5904379/2277667:ℚ), (22716135/9110668:ℚ), (4703764/2277667:ℚ), (13990405/9110668:ℚ), (2336412/2277667:ℚ), (27404/46483:ℚ), (548080/2277667:ℚ), (0:ℚ), (0:ℚ), (1867645/4555334:ℚ), (259701/325381:ℚ), (2277444/2277667:ℚ), (2269670/2277667:ℚ), (3815565/4555334:ℚ), (193596/325381:ℚ), (109616/325381:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (715/9212:ℚ), (10296/52969:ℚ), (2145/7567:ℚ), (2210/7567:ℚ), (36465/185932:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (715/52969:ℚ), (2145/52969:ℚ), (975/15134:ℚ), (5525/92966:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (429/211876:ℚ), (351/52969:ℚ), (1755/185932:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (13/52969:ℚ), (234/325381:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (13/650762:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ)],
  xleft := (1932260/2277667:ℚ), xright := (706942913/840459123:ℚ),
  ys := [(4625508/2277667:ℚ), (17407841/9110668:ℚ), (16375957/9110668:ℚ), (3850692/2277667:ℚ), (1034631/650762:ℚ), (299615385/200434696:ℚ), (844918531/601304088:ℚ), (397010447/300652044:ℚ), (186491953/150326022:ℚ), (58381945/50108674:ℚ), (54808389/50108674:ℚ), (333962/325381:ℚ), (2192489/2277667:ℚ), (2220696047/2241224328:ℚ), (219481877/238428120:ℚ), (1599522851/1867686940:ℚ), (17212119689/21571784157:ℚ), (128472197443/172574273256:ℚ), (1364072704/1961071287:ℚ), (210600491968/323576762355:ℚ), (225535139933/369802014120:ℚ), (42328002403/73960402824:ℚ), (13258801235/24653467608:ℚ), (43669253965/86287136628:ℚ), (18704758439/39221425740:ℚ), (11766403499/26147617160:ℚ), (1111725617/2614761716:ℚ), (413183754/1027227817:ℚ), (575086363/1509395976:ℚ), (12147506377/33618364920:ℚ), (888117109721/2588614098840:ℚ), (9380286347/28762378876:ℚ), (4463286077/14381189438:ℚ), (51023379371/172574273256:ℚ), (8688877051/30816834510:ℚ), (377014042/1400765205:ℚ), (576385981/2241224328:ℚ), (269218661/1094551416:ℚ), (121898492827/517722819768:ℚ), (291976626307/1294307049420:ℚ), (8484156221/39221425740:ℚ), (5117880241/24653467608:ℚ), (819230359/4108911268:ℚ), (84365576/440240493:ℚ), (159050549423/862871366280:ℚ), (153093316127/862871366280:ℚ), (8043275411/47065710888:ℚ), (3876220345/23532855444:ℚ), (133516210/840459123:ℚ)]
}

theorem cut49_1_valid:validCut cut49_1:=by
  refine ⟨by decide,?_,?_,?_,?_⟩
  · unfold checkedFlow
    decide +kernel
  · decide +kernel
  · decide +kernel
  · intro i
    fin_cases i <;> decide +kernel

#print axioms cut49_1_valid

def cut49_2:CutData 49 := {
  cut := 14,
  threshold := [10, 8, 7, 5, 4, 3, 2, 1, 0, 0, 0, 0, 0, 0, 0],
  height := 8, width := 10,
  entries := [(0:ℚ), (9596305/1740081:ℚ), (1658968715/480262356:ℚ), (32173265/15246424:ℚ), (2381530/1905803:ℚ), (85325516/120065589:ℚ), (5103995/13340621:ℚ), (7641500/40021863:ℚ), (10392440/120065589:ℚ), (458490/13340621:ℚ), (2057686/976143:ℚ), (15769925/5856858:ℚ), (9817585/3904572:ℚ), (657730/325381:ℚ), (4273120/2928429:ℚ), (924358/976143:ℚ), (73780/139449:ℚ), (611320/2928429:ℚ), (0:ℚ), (0:ℚ), (5575531/11713716:ℚ), (7023965/7809144:ℚ), (1066325/976143:ℚ), (12346165/11713716:ℚ), (836485/976143:ℚ), (27404/46483:ℚ), (137020/418347:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (65/658:ℚ), (260/1081:ℚ), (1105/3243:ℚ), (1105/3243:ℚ), (30940/139449:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (143/7567:ℚ), (715/12972:ℚ), (1105/12972:ℚ), (85085/1115592:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (143/45402:ℚ), (65/6486:ℚ), (7735/557796:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (13/30268:ℚ), (455/371864:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (13/325381:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ)],
  xleft := (5804158/6833001:ℚ), xright := (10261306/12180567:ℚ),
  ys := [(4536972/2277667:ℚ), (51220115/27332004:ℚ), (48183487/27332004:ℚ), (3776912/2277667:ℚ), (3044869/1952286:ℚ), (38346317/26143656:ℚ), (829336195/601304088:ℚ), (129956181/100217348:ℚ), (183245633/150326022:ℚ), (57408049/50108674:ℚ), (161828111/150326022:ℚ), (987130/976143:ℚ), (2162977/2277667:ℚ), (48730231/54664008:ℚ), (2045258863/2241224328:ℚ), (951440381/1120612164:ℚ), (2437775225/3081683451:ℚ), (3032730991/4108911268:ℚ), (120584885/174847288:ℚ), (47729403835/73960402824:ℚ), (22363137583/36980201412:ℚ), (13990647445/24653467608:ℚ), (4382541155/8217822536:ℚ), (3093152761/6163366902:ℚ), (1457404054/3081683451:ℚ), (1811881/4060189:ℚ), (944996615/2241224328:ℚ), (468296979/1173974648:ℚ), (13973051447/36980201412:ℚ), (26503737737/73960402824:ℚ), (8388471037/24653467608:ℚ), (3986990405/12326733804:ℚ), (316181247/1027227817:ℚ), (3614546011/12326733804:ℚ), (6893964761/24653467608:ℚ), (286128019/1071889896:ℚ), (95275805/373537388:ℚ), (1640205881/6723672984:ℚ), (17271312323/73960402824:ℚ), (98498138/440240493:ℚ), (661154254/3081683451:ℚ), (1269000725/6163366902:ℚ), (696455363/3521923944:ℚ), (15567655/81905208:ℚ), (107314065/586987324:ℚ), (1446132949/8217822536:ℚ), (12536359135/73960402824:ℚ), (549233315/3361836492:ℚ), (1919261/12180567:ℚ)]
}

theorem cut49_2_valid:validCut cut49_2:=by
  refine ⟨by decide,?_,?_,?_,?_⟩
  · unfold checkedFlow
    decide +kernel
  · decide +kernel
  · decide +kernel
  · intro i
    fin_cases i <;> decide +kernel

#print axioms cut49_2_valid

def cut49_3:CutData 49 := {
  cut := 13,
  threshold := [10, 8, 6, 5, 4, 3, 2, 1, 0, 0, 0, 0, 0, 0],
  height := 8, width := 10,
  entries := [(0:ℚ), (510469996/93384347:ℚ), (655125405/186768694:ℚ), (411079465/186768694:ℚ), (125630425/93384347:ℚ), (74358408/93384347:ℚ), (42177918/93384347:ℚ), (3204160/13340621:ℚ), (458490/4060189:ℚ), (611320/13340621:ℚ), (4298463/2277667:ℚ), (5575531/2277667:ℚ), (21071895/9110668:ℚ), (4265300/2277667:ℚ), (12346165/9110668:ℚ), (2007564/2277667:ℚ), (164424/325381:ℚ), (548080/2277667:ℚ), (0:ℚ), (0:ℚ), (39/98:ℚ), (1755/2303:ℚ), (7020/7567:ℚ), (6630/7567:ℚ), (9945/15134:ℚ), (15912/46483:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (715/9212:ℚ), (10296/52969:ℚ), (2145/7567:ℚ), (2210/7567:ℚ), (36465/185932:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (715/52969:ℚ), (2145/52969:ℚ), (975/15134:ℚ), (5525/92966:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (429/211876:ℚ), (351/52969:ℚ), (1755/185932:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (13/52969:ℚ), (234/325381:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (13/650762:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ)],
  xleft := (1947016/2277667:ℚ), xright := (712841624/840459123:ℚ),
  ys := [(4094292/2277667:ℚ), (15401025/9110668:ℚ), (14487189/9110668:ℚ), (3408012/2277667:ℚ), (916583/650762:ℚ), (265853657/200434696:ℚ), (751424515/601304088:ℚ), (354159023/300652044:ℚ), (167014033/150326022:ℚ), (52538569/50108674:ℚ), (49614277/50108674:ℚ), (304450/325381:ℚ), (2015417/2277667:ℚ), (2126316671/2241224328:ℚ), (1974143375/2241224328:ℚ), (305919503/373537388:ℚ), (335723315/440240493:ℚ), (61362261593/86287136628:ℚ), (2665481375/4013355192:ℚ), (321608682295/517722819768:ℚ), (10759192117/18490100706:ℚ), (5767589395/10565771832:ℚ), (12643272581/24653467608:ℚ), (212415514/440240493:ℚ), (1782992795/3922142574:ℚ), (280369472/653690429:ℚ), (2119050925/5229523432:ℚ), (9450419389/24653467608:ℚ), (3356860103/9245050353:ℚ), (25469162155/73960402824:ℚ), (3454869673/10565771832:ℚ), (8940809725/28762378876:ℚ), (2127296296/7190594719:ℚ), (24321647527/86287136628:ℚ), (6627729155/24653467608:ℚ), (575243485/2241224328:ℚ), (6544495/26681242:ℚ), (225367445/960524712:ℚ), (116301842521/517722819768:ℚ), (27862059025/129430704942:ℚ), (8907276379/43143568314:ℚ), (1221386785/6163366902:ℚ), (1564368921/8217822536:ℚ), (4511662945/24653467608:ℚ), (77507270/440240493:ℚ), (29250215147/172574273256:ℚ), (7685188955/47065710888:ℚ), (3704315053/23532855444:ℚ), (127617499/840459123:ℚ)]
}

theorem cut49_3_valid:validCut cut49_3:=by
  refine ⟨by decide,?_,?_,?_,?_⟩
  · unfold checkedFlow
    decide +kernel
  · decide +kernel
  · decide +kernel
  · intro i
    fin_cases i <;> decide +kernel

#print axioms cut49_3_valid

def extCert49:List (ExtRow 49×ℚ) := [
  (.inl (.deficit 0), (605962186700/712930270003:ℚ)),
  (.inl (.orderedY 0 1), (166763369204/101847181429:ℚ)),
  (.inl (.deficit 1), (605962186700/712930270003:ℚ)),
  (.inl (.orderedY 1 2), (5736260890583/2851721080012:ℚ)),
  (.inl (.deficit 2), (138858677338904528696390398051/403017250148228167811171743392:ℚ)),
  (.inl (.strong 2), (203689850130147380286216030749/806034500296456335622343486784:ℚ)),
  (.inl (.orderedY 2 3), (2771318528829/1425860540006:ℚ)),
  (.inl (.strong 3), (302981093350/712930270003:ℚ)),
  (.inl (.orderedY 3 4), (2428645396309/1425860540006:ℚ)),
  (.inl (.deficit 4), (605962186700/712930270003:ℚ)),
  (.inl (.orderedY 4 5), (7000491883246/4990511890021:ℚ)),
  (.inl (.strong 5), (302981093350/712930270003:ℚ)),
  (.inl (.orderedY 5 6), (1402618751151/1280364566536:ℚ)),
  (.inl (.strong 6), (302981093350/712930270003:ℚ)),
  (.inl (.orderedY 6 7), (10875407159047/13443827948628:ℚ)),
  (.inl (.strong 7), (1249562518621/8555163240036:ℚ)),
  (.inl (.orderedX 7 8), (340887228797/611083088574:ℚ)),
  (.inl (.strong 8), (49774629968953/94106795640396:ℚ)),
  (.inl (.orderedX 8 9), (2744531828436/7842232970033:ℚ)),
  (.inl (.strong 9), (15851797301605/31368931880132:ℚ)),
  (.inl (.orderedX 9 10), (2968434462667/15684465940066:ℚ)),
  (.inl (.strong 10), (196124269693413/407796114441716:ℚ)),
  (.inl (.orderedX 10 11), (716843805339/9268093510039:ℚ)),
  (.inl (.strong 11), (29611041778243/64876654570273:ℚ)),
  (.inl (.orderedX 11 12), (72183236199/4990511890021:ℚ)),
  (.inl (.strong 12), (91785500917/212362208086:ℚ)),
  (.inl (.strong 13), (661276044612827431/1562982696417297008:ℚ)),
  (.inl (.orderedX 13 14), (169708564986468/97686418526081063:ℚ)),
  (.inl (.deficit 14), (4621409566344487173/5470439437460539528:ℚ)),
  (.inl (.pair 15), (25234677972534408309/464987352184145859880:ℚ)),
  (.inl (.strong 15), (341542644424877005407/929974704368291719760:ℚ)),
  (.inl (.pair 16), (43226014591804134147835/408165897747243235802664:ℚ)),
  (.inl (.strong 16), (257656104741130174277875/816331795494486471605328:ℚ)),
  (.inl (.pair 17), (147383764748456934958621/960390347640572319535680:ℚ)),
  (.inl (.strong 17), (5987193813640220187653/22334659247455170221760:ℚ)),
  (.inl (.deficit 18), (938356771201790380185253/1452992478105018982953024:ℚ)),
  (.inl (.orderedX 18 19), (286602327554216324478467/1452992478105018982953024:ℚ)),
  (.inl (.deficit 19), (317221802214116644361291/1858478751064559164242240:ℚ)),
  (.inl (.pair 19), (5791278412654604241273731/13319097715962674010402720:ℚ)),
  (.inl (.mean 20), (697196407799375744162758829/2538239479013458161411032640:ℚ)),
  (.inl (.strong 20), (1442690474956057873008125371/5076478958026916322822065280:ℚ)),
  (.inl (.mean 21), (26132577869032756717202601/84607982633781938713701088:ℚ)),
  (.inl (.strong 21), (45196984889481697188493539/169215965267563877427402176:ℚ)),
  (.inl (.mean 22), (3275313742702674380656871/36786079405992147266826560:ℚ)),
  (.inl (.old 22), (1205979983937586064842823/4798184270346801817412160:ℚ)),
  (.inl (.mean 23), (6082061357443213400989461/45856619533497060291523520:ℚ)),
  (.inl (.old 23), (792726392624652141361191049/3347533225945285401281216960:ℚ)),
  (.inl (.mean 24), (34041506662365851594131427/196913719173252082428306880:ℚ)),
  (.inl (.old 24), (131968473159240677956209973/590741157519756247284920640:ℚ)),
  (.inl (.mean 25), (578509970227190454933897/2754038030395134019976320:ℚ)),
  (.inl (.old 25), (581102643125232690081901/2754038030395134019976320:ℚ)),
  (.inl (.mean 26), (315423503792798275352959/7022796977507591750939616:ℚ)),
  (.inl (.pair 26), (5605212140194567463855021/14045593955015183501879232:ℚ)),
  (.inl (.mean 27), (30804263934507642772305053/66214942930785865080287808:ℚ)),
  (.inl (.strong 27), (25018872137373234197370187/132429885861571730160575616:ℚ)),
  (.inl (.mean 28), (32107306730411267854841731/66214942930785865080287808:ℚ)),
  (.inl (.strong 28), (23715829341469609114833509/132429885861571730160575616:ℚ)),
  (.inl (.mean 29), (1261992634833655925913893/2508141777681282768192720:ℚ)),
  (.inl (.strong 29), (852520095161831838088957/5016283555362565536385440:ℚ)),
  (.inl (.mean 30), (100450728184010177837077213/193126916881458773150839440:ℚ)),
  (.inl (.strong 30), (1450389581991683255607959/8982647296812035960504160:ℚ)),
  (.inl (.mean 31), (579142350030535447750005/1514720916717323710986976:ℚ)),
  (.inl (.old 31), (232619164917017747032925/1514720916717323710986976:ℚ)),
  (.inl (.mean 32), (2263779428305912260637557/5597881648737935453647520:ℚ)),
  (.inl (.old 32), (18826019985133018852494163/128751277920972515433892960:ℚ)),
  (.inl (.mean 33), (43772230175183571405525341/103001022336778012347114368:ℚ)),
  (.inl (.old 33), (43063759269964459436191699/309003067010334037041343104:ℚ)),
  (.inl (.mean 34), (71124700037543727316508741/160127639767259935161480320:ℚ)),
  (.inl (.old 34), (63872426410795648361790859/480382919301779805484440960:ℚ)),
  (.inl (.mean 35), (2600180480890396095417153695/7758184146723743858573721504:ℚ)),
  (.inl (.pair 35), (3940430295531646656196461925/15516368293447487717147443008:ℚ)),
  (.inl (.mean 36), (265814717174607123518472601/743413222904732212492322208:ℚ)),
  (.inl (.pair 36), (360926855996055449731972139/1486826445809464424984644416:ℚ)),
  (.inl (.mean 37), (259206054955335622022161271/684722705306990195716612560:ℚ)),
  (.inl (.pair 37), (318055920333432537550616779/1369445410613980391433225120:ℚ)),
  (.inl (.mean 38), (21747969678386760613724317/54608300635446963442651152:ℚ)),
  (.inl (.pair 38), (24290076449859824703220493/109216601270893926885302304:ℚ)),
  (.inl (.mean 39), (659988821252437792977253873/1583640718427961939836883408:ℚ)),
  (.inl (.pair 39), (675114516466713181214145617/3167281436855923879673766816:ℚ)),
  (.inl (.mean 40), (364584038142580066542973/839767158044567422943280:ℚ)),
  (.inl (.pair 40), (343389634525542088034177/1679534316089134845886560:ℚ)),
  (.inl (.mean 41), (4191979870891966173207945/9304714202692131367491424:ℚ)),
  (.inl (.pair 41), (521778249578868375674325/2658489772197751819283264:ℚ)),
  (.inl (.mean 42), (504131594685903682858681/1081943511940945507847840:ℚ)),
  (.inl (.pair 42), (408011151586659666319019/2163887023881891015695680:ℚ)),
  (.inl (.mean 43), (4205618752543533164741581/8752549927632614349693216:ℚ)),
  (.inl (.pair 43), (64761255771837368008151/357246935821739361211968:ℚ)),
  (.inl (.mean 44), (7116068370486521667756128687/14397944630955650605245340320:ℚ)),
  (.inl (.pair 44), (5022255498936541436540783413/28795889261911301210490680640:ℚ)),
  (.inl (.mean 45), (5112559208577095336377999/7572551523994907401075740:ℚ)),
  (.inl (.strong 45), (110569758560665856366099/1316965482433896939317520:ℚ)),
  (.inl (.mean 46), (33481122544178069571137/64447247012722616179368:ℚ)),
  (.inl (.pair 46), (2606467588387052670191/16111811753180654044842:ℚ)),
  (.inl (.mean 47), (1037296111541899127075/1952946879173412611496:ℚ)),
  (.inl (.pair 47), (304577145005936662715/1952946879173412611496:ℚ)),
  (.inl (.mean 48), (14829489064215215003/27352197187302697640:ℚ)),
  (.inl (.pair 48), (4115020184655504911/27352197187302697640:ℚ)),
  (.inr (some cut49_0), (5021947839109049/55059448498864908:ℚ)),
  (.inr (some cut49_1), (620370212828033/3797203344749304:ℚ)),
  (.inr (some cut49_2), (6043065419086679/9832044374797305:ℚ)),
  (.inr (some cut49_3), (354727400338127/2712288103392360:ℚ))]

theorem extCert49_valid:extCertValid extCert49:=by
  unfold extCert49
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨cut49_0_valid,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨cut49_1_valid,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨cut49_2_valid,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨cut49_3_valid,by decide +kernel⟩
  exact ext_valid_nil

theorem extCert49_eq:∀ k,extVector extCert49 k=target (23151765204/3564651350015:ℚ) k:=by
  intro k
  rw [←targetFast_eq]
  rcases k with k|⟨k|⟨k|k⟩⟩ <;> fin_cases k <;> decide +kernel

theorem strong_active_49_sorted {F:ℝ→ℝ}{c:Fin 49→NNReal}{B:ℝ}
    (M:Recurrences F c B univ)(hF:StageShape F)(muB:F 0≤B)
    (bounds:∀ i∈(univ:Finset (Fin 49)),(c i:ℝ)≤B)
    (act:∀ i:Fin 49, B≤F (c i))(sorted:Antitone c):
    3541499584811*M.RB univ≤3564651350015*M.HB univ:=by
  have H:=extended_sorted_bound (by decide : 0<49) (23151765204/3564651350015:ℚ) extCert49 extCert49_valid extCert49_eq M hF muB bounds act sorted
  norm_num at H
  linarith only [H]

#print axioms extCert49_valid
#print axioms extCert49_eq
#print axioms strong_active_49_sorted
end
end StrongAverage
end HeterogeneousSure
end OrderValue
