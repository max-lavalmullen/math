import MathProofs.OrderValueStrongAverage.ExtendedCertificate
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def cut43_0:CutData 43 := {
  cut := 28,
  threshold := [8, 7, 6, 5, 4, 3, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  height := 8, width := 8,
  entries := [(0:ℚ), (105/43:ℚ), (30/43:ℚ), (325/1763:ℚ), (78/1763:ℚ), (33/3526:ℚ), (55/33497:ℚ), (495/2478778:ℚ), (196/43:ℚ), (120/43:ℚ), (2100/1763:ℚ), (728/1763:ℚ), (210/1763:ℚ), (924/33497:ℚ), (5390/1239389:ℚ), (0:ℚ), (108/43:ℚ), (4050/1763:ℚ), (2268/1763:ℚ), (945/1763:ℚ), (5670/33497:ℚ), (43659/1239389:ℚ), (0:ℚ), (0:ℚ), (2340/1763:ℚ), (2808/1763:ℚ), (1890/1763:ℚ), (16380/33497:ℚ), (171990/1239389:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (1170/1763:ℚ), (3375/3526:ℚ), (23625/33497:ℚ), (716625/2478778:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (540/1763:ℚ), (16200/33497:ℚ), (396900/1239389:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (4140/33497:ℚ), (217350/1239389:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (45540/1239389:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ)],
  xleft := (36/43:ℚ), xright := (36/43:ℚ),
  ys := [(84/43:ℚ), (78/43:ℚ), (2970/1763:ℚ), (13794/8815:ℚ), (28446/19565:ℚ), (633699/468958:ℚ), (283396993/225568798:ℚ), (18828656/16112057:ℚ), (87609706/80560285:ℚ), (6274923/6196945:ℚ), (15200001/16112057:ℚ), (2306868/2622893:ℚ), (92545044/112784399:ℚ), (66467313/86757230:ℚ), (8872941/12393890:ℚ), (829862/1239389:ℚ), (776864/1239389:ℚ), (9463388/16112057:ℚ), (23898204/43378615:ℚ), (15353202/29680105:ℚ), (2886258/5936021:ℚ), (775971/1696006:ℚ), (56229/130462:ℚ), (1723404/4240015:ℚ), (30915214/80560285:ℚ), (40909187/112784399:ℚ), (2977733/8675723:ℚ), (2820840/8675723:ℚ), (1910832/6196945:ℚ), (3628251/12393890:ℚ), (8965617/32224114:ℚ), (328074/1239389:ℚ), (28433052/112784399:ℚ), (135530842/563921995:ℚ), (129331918/563921995:ℚ), (154/703:ℚ), (1914/9139:ℚ), (99/494:ℚ), (1023/5330:ℚ), (264/1435:ℚ), (2178/12341:ℚ), (51/301:ℚ), (7/43:ℚ)]
}

theorem cut43_0_valid:validCut cut43_0:=by
  refine ⟨by decide,?_,?_,?_,?_⟩
  · unfold checkedFlow
    decide +kernel
  · decide +kernel
  · decide +kernel
  · intro i
    fin_cases i <;> decide +kernel

#print axioms cut43_0_valid

def cut43_1:CutData 43 := {
  cut := 12,
  threshold := [9, 7, 6, 5, 4, 3, 2, 1, 0, 0, 0, 0, 0],
  height := 8, width := 9,
  entries := [(0:ℚ), (6322016/1239389:ℚ), (27277365/8675723:ℚ), (16271900/8675723:ℚ), (1331419/1239389:ℚ), (18816969/32224114:ℚ), (366792/1239389:ℚ), (337125/2478778:ℚ), (67425/1239389:ℚ), (84/43:ℚ), (744/301:ℚ), (27900/12341:ℚ), (21576/12341:ℚ), (26970/22919:ℚ), (291276/435461:ℚ), (339822/1239389:ℚ), (0:ℚ), (0:ℚ), (132/301:ℚ), (10230/12341:ℚ), (12276/12341:ℚ), (148335/160433:ℚ), (296670/435461:ℚ), (5607063/16112057:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (1100/12341:ℚ), (2728/12341:ℚ), (51150/160433:ℚ), (988900/3048227:ℚ), (3461150/16112057:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (198/12341:ℚ), (15345/320866:ℚ), (230175/3048227:ℚ), (2225025/32224114:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (396/160433:ℚ), (24552/3048227:ℚ), (184140/16112057:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (132/435461:ℚ), (14322/16112057:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (396/16112057:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ)],
  xleft := (36/43:ℚ), xright := (1035453/1239389:ℚ),
  ys := [(84/43:ℚ), (78/43:ℚ), (2970/1763:ℚ), (13794/8815:ℚ), (28446/19565:ℚ), (633699/468958:ℚ), (283396993/225568798:ℚ), (18828656/16112057:ℚ), (87609706/80560285:ℚ), (6274923/6196945:ℚ), (15200001/16112057:ℚ), (2306868/2622893:ℚ), (2430984/2750839:ℚ), (71095713/86757230:ℚ), (9431241/12393890:ℚ), (877022/1239389:ℚ), (2450212/3718167:ℚ), (207948548/338353197:ℚ), (323712607/563921995:ℚ), (2725229722/5075297955:ℚ), (510597694/1015059591:ℚ), (15207385/32224114:ℚ), (3297253/7436334:ℚ), (100827668/241680855:ℚ), (221673338/563921995:ℚ), (125493545/338353197:ℚ), (9120526/26027169:ℚ), (2876140/8675723:ℚ), (17514148/55772505:ℚ), (33221539/111545010:ℚ), (9113189/32224114:ℚ), (90966466/338353197:ℚ), (86574056/338353197:ℚ), (137470962/563921995:ℚ), (131110373/563921995:ℚ), (275098/1239389:ℚ), (3417534/16112057:ℚ), (58840021/290017026:ℚ), (1971602821/10150595910:ℚ), (8073456/43378615:ℚ), (1548494/8675723:ℚ), (1486213/8675723:ℚ), (203936/1239389:ℚ)]
}

theorem cut43_1_valid:validCut cut43_1:=by
  refine ⟨by decide,?_,?_,?_,?_⟩
  · unfold checkedFlow
    decide +kernel
  · decide +kernel
  · decide +kernel
  · intro i
    fin_cases i <;> decide +kernel

#print axioms cut43_1_valid

def cut43_2:CutData 43 := {
  cut := 11,
  threshold := [9, 7, 6, 5, 4, 3, 2, 1, 0, 0, 0, 0],
  height := 8, width := 9,
  entries := [(0:ℚ), (6546252/1239389:ℚ), (29221716/8675723:ℚ), (18063700/8675723:ℚ), (10741252/8675723:ℚ), (11280652/16112057:ℚ), (5958572/16112057:ℚ), (219356/1239389:ℚ), (89900/1239389:ℚ), (77/43:ℚ), (704/301:ℚ), (27280/12341:ℚ), (21824/12341:ℚ), (197780/160433:ℚ), (316448/435461:ℚ), (4984056/16112057:ℚ), (0:ℚ), (0:ℚ), (110/301:ℚ), (8800/12341:ℚ), (10912/12341:ℚ), (136400/160433:ℚ), (1977800/3048227:ℚ), (5537840/16112057:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (825/12341:ℚ), (2112/12341:ℚ), (40920/160433:ℚ), (818400/3048227:ℚ), (2966700/16112057:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (132/12341:ℚ), (5280/160433:ℚ), (163680/3048227:ℚ), (818400/16112057:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (33/22919:ℚ), (2112/435461:ℚ), (114576/16112057:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (66/435461:ℚ), (7392/16112057:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (165/16112057:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ)],
  xleft := (36/43:ℚ), xright := (8278549/9915112:ℚ),
  ys := [(84/43:ℚ), (78/43:ℚ), (2970/1763:ℚ), (13794/8815:ℚ), (28446/19565:ℚ), (633699/468958:ℚ), (283396993/225568798:ℚ), (18828656/16112057:ℚ), (87609706/80560285:ℚ), (6274923/6196945:ℚ), (15200001/16112057:ℚ), (216797673/225568798:ℚ), (200726163/225568798:ℚ), (143150601/173514460:ℚ), (18985857/24787780:ℚ), (47707/66994:ℚ), (11504471/17351446:ℚ), (557821253/902275192:ℚ), (23441131439/40602383640:ℚ), (2740361237/5075297955:ℚ), (57037679/112784399:ℚ), (22929521/48336171:ℚ), (21539797/48336171:ℚ), (236408227/563921995:ℚ), (668150549/1691765985:ℚ), (1008528169/2706825576:ℚ), (24429009/69405784:ℚ), (51992875/156163014:ℚ), (1851289/5870790:ℚ), (7412537/24787780:ℚ), (9372371/33010068:ℚ), (182634169/676706394:ℚ), (57933149/225568798:ℚ), (3311428943/13534127880:ℚ), (3157959937/13534127880:ℚ), (3588860/16112057:ℚ), (30863888/145008513:ℚ), (413273597/2030119182:ℚ), (219794619/1127843990:ℚ), (8099806/43378615:ℚ), (1553464/8675723:ℚ), (11927259/69405784:ℚ), (1636563/9915112:ℚ)]
}

theorem cut43_2_valid:validCut cut43_2:=by
  refine ⟨by decide,?_,?_,?_,?_⟩
  · unfold checkedFlow
    decide +kernel
  · decide +kernel
  · decide +kernel
  · intro i
    fin_cases i <;> decide +kernel

#print axioms cut43_2_valid

def extCert43:List (ExtRow 43×ℚ) := [
  (.inl (.strong 0), (18/43:ℚ)),
  (.inl (.orderedY 0 1), (1266/989:ℚ)),
  (.inl (.deficit 1), (36/43:ℚ)),
  (.inl (.orderedY 1 2), (1485/989:ℚ)),
  (.inl (.strong 2), (18/43:ℚ)),
  (.inl (.orderedY 2 3), (55674/40549:ℚ)),
  (.inl (.deficit 3), (36/43:ℚ)),
  (.inl (.orderedY 3 4), (228018/202745:ℚ)),
  (.inl (.deficit 4), (36/43:ℚ)),
  (.inl (.orderedY 4 5), (3137490/3689959:ℚ)),
  (.inl (.deficit 5), (17124948/70109221:ℚ)),
  (.inl (.orderedX 5 6), (41571144/70109221:ℚ)),
  (.inl (.deficit 6), (2741044052/2594041177:ℚ)),
  (.inl (.orderedX 6 7), (138406240/370577311:ℚ)),
  (.inl (.deficit 7), (9911428852656109741/131576898738423219900:ℚ)),
  (.inl (.strong 7), (122829828081523911659/263153797476846439800:ℚ)),
  (.inl (.orderedX 7 8), (74800366/370577311:ℚ)),
  (.inl (.strong 8), (9750572864/20381752105:ℚ)),
  (.inl (.orderedX 8 9), (128974374/1567827085:ℚ)),
  (.inl (.strong 9), (708389622/1567827085:ℚ)),
  (.inl (.orderedX 9 10), (450810/28505947:ℚ)),
  (.inl (.strong 10), (157722384/370577311:ℚ)),
  (.inl (.orderedX 10 11), (666534/370577311:ℚ)),
  (.inl (.strong 11), (40213861017/95979523549:ℚ)),
  (.inl (.pair 12), (79859602728/2975365230019:ℚ)),
  (.inl (.strong 12), (89467060113/228874248463:ℚ)),
  (.inl (.pair 13), (968086527153/11901460920076:ℚ)),
  (.inl (.strong 13), (93107883945/276778160932:ℚ)),
  (.inl (.strong 14), (111584870916153/317157850464728:ℚ)),
  (.inl (.orderedX 14 15), (773481155375307/5867420233597468:ℚ)),
  (.inl (.deficit 15), (534249322348737/14668550583993670:ℚ)),
  (.inl (.old 15), (76497238175193/246530261915860:ℚ)),
  (.inl (.deficit 16), (38237549466426/97419216402235:ℚ)),
  (.inl (.pair 16), (668893338230352/3019995708469285:ℚ)),
  (.inl (.deficit 17), (2459529425845152/7851988842020141:ℚ)),
  (.inl (.pair 17), (2050331209973307/7851988842020141:ℚ)),
  (.inl (.pair 18), (866271383099247/15099978542346425:ℚ)),
  (.inl (.old 18), (190933522515808/794735712755075:ℚ)),
  (.inl (.pair 19), (48786755330451412/308470990222219825:ℚ)),
  (.inl (.old 19), (160148311852345126/925412970666659475:ℚ)),
  (.inl (.pair 20), (1780431706276867216/7094832775111055975:ℚ)),
  (.inl (.old 20), (2366738505250968418/21284498325333167925:ℚ)),
  (.inl (.deficit 21), (34973704809515424/644984797737368725:ℚ)),
  (.inl (.pair 21), (251949598404546963/644984797737368725:ℚ)),
  (.inl (.mean 22), (2338080620082217/5608563458585815:ℚ)),
  (.inl (.strong 22), (335395814048639/1602446702453090:ℚ)),
  (.inl (.mean 23), (3682575679782057/15099978542346425:ℚ)),
  (.inl (.old 23), (2977725956605831/15099978542346425:ℚ)),
  (.inl (.mean 24), (54450408772722464/196299721050503525:ℚ)),
  (.inl (.old 24), (109554387372071686/588899163151510575:ℚ)),
  (.inl (.mean 25), (4655827700190733/15099978542346425:ℚ)),
  (.inl (.old 25), (7959925849408817/45299935627039275:ℚ)),
  (.inl (.mean 26), (726852925258806/2157139791763775:ℚ)),
  (.inl (.old 26), (358465860608948/2157139791763775:ℚ)),
  (.inl (.mean 27), (31360087802067/86285591670551:ℚ)),
  (.inl (.old 27), (13576644160453/86285591670551:ℚ)),
  (.inl (.mean 28), (44050967602771/113533673250725:ℚ)),
  (.inl (.old 28), (965282122633001/6471419375291325:ℚ)),
  (.inl (.mean 29), (329717950709507/802656666702800:ℚ)),
  (.inl (.old 29), (14658136232861599/103542710004661200:ℚ)),
  (.inl (.mean 30), (481399401031857081/1114475835641568400:ℚ)),
  (.inl (.old 30), (4647154229832066963/34548750904888620400:ℚ)),
  (.inl (.mean 31), (1636583140513336654/2823695987418781475:ℚ)),
  (.inl (.strong 31), (9764361800834854/76316107768075175:ℚ)),
  (.inl (.mean 32), (3301851035500341/7025463700754863:ℚ)),
  (.inl (.old 32), (524603136601651/4305929364978787:ℚ)),
  (.inl (.mean 33), (27318607726229727/56085634585858150:ℚ)),
  (.inl (.old 33), (6513301819332391/56085634585858150:ℚ)),
  (.inl (.mean 34), (910139999684373/1809214018898650:ℚ)),
  (.inl (.old 34), (887817771143397/8012233512265450:ℚ)),
  (.inl (.mean 35), (11648658888012/22488225575725:ℚ)),
  (.inl (.old 35), (3301215780038/31193345153425:ℚ)),
  (.inl (.mean 36), (32044161625834/74384130750475:ℚ)),
  (.inl (.pair 36), (25553826472/126288846775:ℚ)),
  (.inl (.mean 37), (147580186476950/270758235931729:ℚ)),
  (.inl (.old 37), (2536558885384/26202409928877:ℚ)),
  (.inl (.mean 38), (4209642233297854/9059987125407855:ℚ)),
  (.inl (.pair 38), (112662125158/607604260305:ℚ)),
  (.inl (.mean 39), (111514871463354/232307362189945:ℚ)),
  (.inl (.pair 39), (17313828724134/97419216402235:ℚ)),
  (.inl (.mean 40), (9173747306301822/18551402209168465:ℚ)),
  (.inl (.pair 40), (3162803527317384/18551402209168465:ℚ)),
  (.inl (.mean 41), (3575568478139802/7036738768994935:ℚ)),
  (.inl (.pair 41), (1151748484556004/7036738768994935:ℚ)),
  (.inl (.mean 42), (17050772703402/32729017530209:ℚ)),
  (.inl (.pair 42), (5146858874466/32729017530209:ℚ)),
  (.inr (some cut43_0), (259933657/1740486475:ℚ)),
  (.inr (some cut43_1), (681671058/1740486475:ℚ)),
  (.inr (some cut43_2), (159776352/348097295:ℚ))]

theorem extCert43_valid:extCertValid extCert43:=by
  unfold extCert43
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨cut43_0_valid,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨cut43_1_valid,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨cut43_2_valid,by decide +kernel⟩
  exact ext_valid_nil

theorem extCert43_eq:∀ k,extVector extCert43 k=target (79/10879:ℚ) k:=by
  intro k
  rw [←targetFast_eq]
  rcases k with k|⟨k|⟨k|k⟩⟩ <;> fin_cases k <;> decide +kernel

theorem strong_active_43_sorted {F:ℝ→ℝ}{c:Fin 43→NNReal}{B:ℝ}
    (M:Recurrences F c B univ)(hF:StageShape F)(muB:F 0≤B)
    (bounds:∀ i∈(univ:Finset (Fin 43)),(c i:ℝ)≤B)
    (act:∀ i:Fin 43, B≤F (c i))(sorted:Antitone c):
    10800*M.RB univ≤10879*M.HB univ:=by
  have H:=extended_sorted_bound (by decide : 0<43) (79/10879:ℚ) extCert43 extCert43_valid extCert43_eq M hF muB bounds act sorted
  norm_num at H
  linarith only [H]

#print axioms extCert43_valid
#print axioms extCert43_eq
#print axioms strong_active_43_sorted
end
end StrongAverage
end HeterogeneousSure
end OrderValue
