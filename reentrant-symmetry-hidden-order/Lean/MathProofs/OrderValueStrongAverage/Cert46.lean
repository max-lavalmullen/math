import MathProofs.OrderValueStrongAverage.ExtendedCertificate
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def cut46_0:CutData 46 := {
  cut := 43,
  threshold := [4, 4, 4, 4, 4, 4, 3, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  height := 9, width := 4,
  entries := [(0:ℚ), (12/23:ℚ), (7/345:ℚ), (1/2530:ℚ), (172/23:ℚ), (301/345:ℚ), (129/2530:ℚ), (1/759:ℚ), (2107/345:ℚ), (2709/2530:ℚ), (21/253:ℚ), (2/759:ℚ), (12341/2530:ℚ), (287/253:ℚ), (82/759:ℚ), (1/253:ℚ), (2870/759:ℚ), (820/759:ℚ), (30/253:ℚ), (7/1518:ℚ), (2132/759:ℚ), (234/253:ℚ), (273/2530:ℚ), (14/3795:ℚ), (494/253:ℚ), (1729/2530:ℚ), (266/3795:ℚ), (0:ℚ), (9139/7590:ℚ), (1406/3795:ℚ), (0:ℚ), (0:ℚ), (703/1265:ℚ), (0:ℚ), (0:ℚ), (0:ℚ)],
  xleft := (19/23:ℚ), xright := (19/23:ℚ),
  ys := [(60/23:ℚ), (166/69:ℚ), (8423/3795:ℚ), (111429/54395:ℚ), (196438/103845:ℚ), (1488281/851529:ℚ), (5503817/3406116:ℚ), (28369487/18976932:ℚ), (72232889/52186563:ℚ), (7437047/5798507:ℚ), (41385055/34791042:ℚ), (24448357/22139754:ℚ), (18932247/18449795:ℚ), (44705576/46834095:ℚ), (1034333/1163580:ℚ), (17533/21156:ℚ), (12274/15867:ℚ), (57352/79335:ℚ), (1018/1505:ℚ), (430126/678755:ℚ), (24127832/40589549:ℚ), (3237393/5798507:ℚ), (5535577/10542740:ℚ), (5212511/10542740:ℚ), (40544849/86977605:ℚ), (160755235/365305941:ℚ), (2125091/5109174:ℚ), (1117257/2838430:ℚ), (226837/608235:ℚ), (215174/608235:ℚ), (599409/1784156:ℚ), (1709621/5352468:ℚ), (2847496/9366819:ℚ), (3206234/11069877:ℚ), (9173609/33209631:ℚ), (13762175/52186563:ℚ), (1461206/5798507:ℚ), (47/195:ℚ), (7379/31980:ℚ), (1269/5740:ℚ), (7849/37023:ℚ), (47/231:ℚ), (2773/14190:ℚ), (4277/22770:ℚ), (187/1035:ℚ), (4/23:ℚ)]
}

theorem cut46_0_valid:validCut cut46_0:=by
  refine ⟨by decide,?_,?_,?_,?_⟩
  · unfold checkedFlow
    decide +kernel
  · decide +kernel
  · decide +kernel
  · intro i
    fin_cases i <;> decide +kernel

#print axioms cut46_0_valid

def cut46_1:CutData 46 := {
  cut := 6,
  threshold := [8, 7, 6, 5, 4, 3, 2],
  height := 7, width := 8,
  entries := [(0:ℚ), (140/23:ℚ), (104/23:ℚ), (2470/759:ℚ), (73112/32637:ℚ), (109668/76153:ℚ), (365560/446039:ℚ), (155363/446039:ℚ), (21/23:ℚ), (32/23:ℚ), (390/253:ℚ), (15808/10879:ℚ), (91390/76153:ℚ), (2632032/3122273:ℚ), (191919/446039:ℚ), (0:ℚ), (2/23:ℚ), (50/253:ℚ), (3120/10879:ℚ), (24700/76153:ℚ), (913900/3122273:ℚ), (82251/446039:ℚ), (0:ℚ), (0:ℚ), (5/759:ℚ), (640/32637:ℚ), (2600/76153:ℚ), (395200/9366819:ℚ), (45695/1338117:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (4/10879:ℚ), (100/76153:ℚ), (7800/3122273:ℚ), (1235/446039:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (1/76153:ℚ), (160/3122273:ℚ), (39/446039:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (2/9366819:ℚ), (1/1338117:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ)],
  xleft := (39/46:ℚ), xright := (39/46:ℚ),
  ys := [(42/23:ℚ), (196/115:ℚ), (35/22:ℚ), (161581/108790:ℚ), (12281/8855:ℚ), (367684/283843:ℚ), (41222561/34061160:ℚ), (5503817/4865880:ℚ), (2830235/2676234:ℚ), (21523/21758:ℚ), (1651629/1784156:ℚ), (4920563/5676860:ℚ), (2304959/2838430:ℚ), (23768713/31222730:ℚ), (12741133/17841560:ℚ), (312019/465432:ℚ), (3331/5289:ℚ), (15659/26445:ℚ), (34381/61705:ℚ), (356173/678755:ℚ), (1544376/3122273:ℚ), (1040769/2230195:ℚ), (714801/1621960:ℚ), (675663/1621960:ℚ), (5274073/13381170:ℚ), (304039/814506:ℚ), (66292307/187336380:ℚ), (381249/1135372:ℚ), (129331/405490:ℚ), (122963/405490:ℚ), (1029781/3568312:ℚ), (4904711/17841560:ℚ), (4091896/15611365:ℚ), (213002/851529:ℚ), (406915/1703058:ℚ), (611321/2676234:ℚ), (487451/2230195:ℚ), (466806/2230195:ℚ), (329/1640:ℚ), (2209/11480:ℚ), (4559/24682:ℚ), (1175/6622:ℚ), (4841/28380:ℚ), (2491/15180:ℚ), (109/690:ℚ), (7/46:ℚ)]
}

theorem cut46_1_valid:validCut cut46_1:=by
  refine ⟨by decide,?_,?_,?_,?_⟩
  · unfold checkedFlow
    decide +kernel
  · decide +kernel
  · decide +kernel
  · intro i
    fin_cases i <;> decide +kernel

#print axioms cut46_1_valid

def cut46_2:CutData 46 := {
  cut := 13,
  threshold := [9, 8, 6, 5, 4, 3, 2, 1, 0, 0, 0, 0, 0, 0],
  height := 8, width := 9,
  entries := [(0:ℚ), (2133357/405490:ℚ), (663728/202745:ℚ), (1206334/608235:ℚ), (235724/202745:ℚ), (185194/283843:ℚ), (208568/608235:ℚ), (32364/202745:ℚ), (10788/202745:ℚ), (812953/405490:ℚ), (515006/202745:ℚ), (474562/202745:ℚ), (224440/121647:ℚ), (368218/283843:ℚ), (1161508/1419215:ℚ), (276892/608235:ℚ), (43152/202745:ℚ), (0:ℚ), (52/115:ℚ), (39/46:ℚ), (4992/4945:ℚ), (6448/6923:ℚ), (193440/283843:ℚ), (70122/202745:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (13/138:ℚ), (1144/4945:ℚ), (2288/6923:ℚ), (283712/851529:ℚ), (8866/40549:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (52/2967:ℚ), (715/13846:ℚ), (22880/283843:ℚ), (8866/121647:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (39/13846:ℚ), (2574/283843:ℚ), (2574/202745:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (104/283843:ℚ), (429/405490:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (13/405490:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ)],
  xleft := (4458417/5271370:ℚ), xright := (3749271/4460390:ℚ),
  ys := [(5007174/2635685:ℚ), (4686308/2635685:ℚ), (96521023/57985070:ℚ), (90394721/57985070:ℚ), (296420407/202947745:ℚ), (25258748/18449795:ℚ), (113703241/88559016:ℚ), (76210037/63256440:ℚ), (196781419/173955210:ℚ), (61630843/57985070:ℚ), (115899981/115970140:ℚ), (69404471/73799180:ℚ), (32683043/36899590:ℚ), (5539109/6244546:ℚ), (14720731/17841560:ℚ), (41126719/53524680:ℚ), (4357609/6082350:ℚ), (4068211/6082350:ℚ), (7098817/11353720:ℚ), (657819637/1124018280:ℚ), (2003790671/3653059410:ℚ), (447760217/869776050:ℚ), (1683175157/3479104200:ℚ), (316783823/695820840:ℚ), (74624707/173955210:ℚ), (164289141/405895490:ℚ), (716354257/1873363800:ℚ), (20534151/56768600:ℚ), (1250243/3649410:ℚ), (237113/729882:ℚ), (402641/1305480:ℚ), (78454291/267623400:ℚ), (130642517/468340950:ℚ), (323561983/1217686470:ℚ), (1234160549/4870745880:ℚ), (11219563/46388056:ℚ), (66999869/289925350:ℚ), (576692339/2609328150:ℚ), (8029613/37953864:ℚ), (168391/830760:ℚ), (551689/2838430:ℚ), (29119581/156113650:ℚ), (47944559/267623400:ℚ), (9216613/53524680:ℚ), (2216323/13381170:ℚ), (711119/4460390:ℚ)]
}

theorem cut46_2_valid:validCut cut46_2:=by
  refine ⟨by decide,?_,?_,?_,?_⟩
  · unfold checkedFlow
    decide +kernel
  · decide +kernel
  · decide +kernel
  · intro i
    fin_cases i <;> decide +kernel

#print axioms cut46_2_valid

def extCert46:List (ExtRow 46×ℚ) := [
  (.inl (.deficit 0), (7924787016/9387958645:ℚ)),
  (.inl (.orderedY 0 1), (13741092112/9387958645:ℚ)),
  (.inl (.deficit 1), (223416607139347409/339506759798234028:ℚ)),
  (.inl (.strong 1), (315879583565672267/3395067597982340280:ℚ)),
  (.inl (.orderedY 1 2), (3317268430/1877591729:ℚ)),
  (.inl (.orderedX 2 3), (7924787016/9387958645:ℚ)),
  (.inl (.orderedY 2 3), (3724587762/4489893265:ℚ)),
  (.inl (.strong 3), (564852672407/4440504439085:ℚ)),
  (.inl (.orderedX 3 4), (6367143172322/4440504439085:ℚ)),
  (.inl (.strong 4), (1011556743089/888100887817:ℚ)),
  (.inl (.orderedY 4 5), (649902556538/565155110429:ℚ)),
  (.inl (.old 5), (102826032207/5037252071215:ℚ)),
  (.inl (.strong 5), (90704800342173/231713595275890:ℚ)),
  (.inl (.orderedY 5 6), (98409806407866/115856797637945:ℚ)),
  (.inl (.strong 6), (3962393508/9387958645:ℚ)),
  (.inl (.orderedY 6 7), (5060151487031/8477326656435:ℚ)),
  (.inl (.strong 7), (79958175978256/347570392913835:ℚ)),
  (.inl (.orderedX 7 8), (133483037736856/347570392913835:ℚ)),
  (.inl (.strong 8), (276258269872762/546182046007455:ℚ)),
  (.inl (.orderedX 8 9), (12001317732084/55409772783365:ℚ)),
  (.inl (.strong 9), (87747177871916/182060682002485:ℚ)),
  (.inl (.orderedX 9 10), (123367579840124/1274424774017395:ℚ)),
  (.inl (.strong 10), (83386273630511/182060682002485:ℚ)),
  (.inl (.orderedX 10 11), (2887046474726/115856797637945:ℚ)),
  (.inl (.deficit 11), (100686843039182/115856797637945:ℚ)),
  (.inl (.pair 12), (2365035552756/115856797637945:ℚ)),
  (.inl (.strong 12), (3579604825344/8912061356765:ℚ)),
  (.inl (.pair 13), (1096206610601/98032674924415:ℚ)),
  (.inl (.strong 13), (40046497651723/98032674924415:ℚ)),
  (.inl (.pair 14), (1844561115989/28009335692690:ℚ)),
  (.inl (.strong 14), (1982099448935/5601867138538:ℚ)),
  (.inl (.deficit 15), (8490978337257/14004667846345:ℚ)),
  (.inl (.pair 15), (3264080023407/28009335692690:ℚ)),
  (.inl (.deficit 16), (2045673609837058/3991330336208325:ℚ)),
  (.inl (.pair 16), (652259011476091/3991330336208325:ℚ)),
  (.inl (.deficit 17), (1699932692082122/3991330336208325:ℚ)),
  (.inl (.pair 17), (825129470353559/3991330336208325:ℚ)),
  (.inl (.deficit 18), (1654380159633/4782081703630:ℚ)),
  (.inl (.pair 18), (2359542207423/9564163407260:ℚ)),
  (.inl (.deficit 19), (6237835059859/22916729203110:ℚ)),
  (.inl (.pair 19), (142974864833503/504168042468420:ℚ)),
  (.inl (.mean 20), (86739611029327/1529309728820874:ℚ)),
  (.inl (.old 20), (5984563809775909/22939645932313110:ℚ)),
  (.inl (.mean 21), (953024910612662/2730910230037275:ℚ)),
  (.inl (.strong 21), (669605734858409/2730910230037275:ℚ)),
  (.inl (.mean 22), (134001481392697/910303410012425:ℚ)),
  (.inl (.old 22), (630077312050463/2730910230037275:ℚ)),
  (.inl (.mean 23), (170488608007892/910303410012425:ℚ)),
  (.inl (.old 23), (593590185435268/2730910230037275:ℚ)),
  (.inl (.mean 24), (122513159765951/546182046007455:ℚ)),
  (.inl (.old 24), (67186823259989/327709227604473:ℚ)),
  (.inl (.mean 25), (988415610016819/3823274322052185:ℚ)),
  (.inl (.old 25), (2220715322444453/11469822966156555:ℚ)),
  (.inl (.mean 26), (32998598228853443/113717902912321400:ℚ)),
  (.inl (.old 26), (62452475659738237/341153708736964200:ℚ)),
  (.inl (.mean 27), (1218218520187793/2472128324180900:ℚ)),
  (.inl (.strong 27), (1791500998179691/10337991173847400:ℚ)),
  (.inl (.mean 28), (451493629965074/1302434109710085:ℚ)),
  (.inl (.old 28), (58338799779698/355209302648205:ℚ)),
  (.inl (.mean 29), (968645188993853/2604868219420170:ℚ)),
  (.inl (.old 29), (110708696917241/710418605296410:ℚ)),
  (.inl (.mean 30), (22142704194509/56018671385380:ℚ)),
  (.inl (.old 30), (24877529248147/168056014156140:ℚ)),
  (.inl (.mean 31), (116812570542623/280093356926900:ℚ)),
  (.inl (.old 31), (118288596670657/840280070780700:ℚ)),
  (.inl (.mean 32), (5567793831661/12731516223950:ℚ)),
  (.inl (.old 32), (56304851458369/420140035390350:ℚ)),
  (.inl (.mean 33), (232569720342625/509769909606958:ℚ)),
  (.inl (.old 33), (976572019927723/7646548644104370:ℚ)),
  (.inl (.mean 34), (178756668269863777/377229733109148920:ℚ)),
  (.inl (.old 34), (137877583732981727/1131689199327446760:ℚ)),
  (.inl (.mean 35), (95739547490599217/255977318895493910:ℚ)),
  (.inl (.pair 35), (23823881845123475/102390927558197564:ℚ)),
  (.inl (.mean 36), (6824624243632202/17295764790236075:ℚ)),
  (.inl (.pair 36), (3846436415893919/17295764790236075:ℚ)),
  (.inl (.mean 37), (1923181699136/4647039529275:ℚ)),
  (.inl (.pair 37), (42986754364/202045196925:ℚ)),
  (.inl (.mean 38), (16458680782798/38105724140055:ℚ)),
  (.inl (.pair 38), (30683819953/150615510435:ℚ)),
  (.inl (.mean 39), (614034488974/1367897789643:ℚ)),
  (.inl (.pair 39), (5278003973/27033553155:ℚ)),
  (.inl (.mean 40), (45569447461416/98032674924415:ℚ)),
  (.inl (.pair 40), (72561187872/387480928555:ℚ)),
  (.inl (.mean 41), (5736701973312/11955204259075:ℚ)),
  (.inl (.pair 41), (93437042268/519791489525:ℚ)),
  (.inl (.mean 42), (1687360871063/3415772645450:ℚ)),
  (.inl (.pair 42), (51292457999/297023708300:ℚ)),
  (.inl (.mean 43), (24180208501/47661943890:ℚ)),
  (.inl (.pair 43), (15825662267/95323887780:ℚ)),
  (.inl (.mean 44), (582336685244/1120055681415:ℚ)),
  (.inl (.pair 44), (178900638902/1120055681415:ℚ)),
  (.inl (.mean 45), (198554257878/373351893805:ℚ)),
  (.inl (.pair 45), (57412531569/373351893805:ℚ)),
  (.inr (some cut46_0), (521613/6279571:ℚ)),
  (.inr (some cut46_2), (5757958/6279571:ℚ))]

theorem extCert46_valid:extCertValid extCert46:=by
  unfold extCert46
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨cut46_0_valid,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨cut46_2_valid,by decide +kernel⟩
  exact ext_valid_nil

theorem extCert46_eq:∀ k,extVector extCert46 k=target (68/9917:ℚ) k:=by
  intro k
  rw [←targetFast_eq]
  rcases k with k|⟨k|⟨k|k⟩⟩ <;> fin_cases k <;> decide +kernel

theorem strong_active_46_sorted {F:ℝ→ℝ}{c:Fin 46→NNReal}{B:ℝ}
    (M:Recurrences F c B univ)(hF:StageShape F)(muB:F 0≤B)
    (bounds:∀ i∈(univ:Finset (Fin 46)),(c i:ℝ)≤B)
    (act:∀ i:Fin 46, B≤F (c i))(sorted:Antitone c):
    9849*M.RB univ≤9917*M.HB univ:=by
  have H:=extended_sorted_bound (by decide : 0<46) (68/9917:ℚ) extCert46 extCert46_valid extCert46_eq M hF muB bounds act sorted
  norm_num at H
  linarith only [H]

#print axioms extCert46_valid
#print axioms extCert46_eq
#print axioms strong_active_46_sorted
end
end StrongAverage
end HeterogeneousSure
end OrderValue
