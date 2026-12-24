import MathProofs.OrderValueStrongAverage.ExtendedCertificate
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def cut40_0:CutData 40 := {
  cut := 18,
  threshold := [8, 7, 6, 5, 4, 3, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  height := 8, width := 8,
  entries := [(0:ℚ), (77/20:ℚ), (231/130:ℚ), (385/494:ℚ), (154/481:ℚ), (231/1924:ℚ), (187/4810:ℚ), (22/2405:ℚ), (63/20:ℚ), (198/65:ℚ), (2079/988:ℚ), (11088/9139:ℚ), (1155/1924:ℚ), (594/2405:ℚ), (693/9620:ℚ), (0:ℚ), (153/130:ℚ), (1683/988:ℚ), (70686/45695:ℚ), (19635/18278:ℚ), (561/962:ℚ), (2079/9620:ℚ), (0:ℚ), (0:ℚ), (102/247:ℚ), (35904/45695:ℚ), (7854/9139:ℚ), (5984/9139:ℚ), (154/481:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (1224/9139:ℚ), (2805/9139:ℚ), (3366/9139:ℚ), (2310/9139:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (357/9139:ℚ), (4488/45695:ℚ), (4851/45695:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (34/3515:ℚ), (77/3515:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (6/3515:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ)],
  xleft := (33/40:ℚ), xright := (33/40:ℚ),
  ys := [(21/10:ℚ), (126/65:ℚ), (8841/4940:ℚ), (60417/36556:ℚ), (10733/7030:ℚ), (1805213/1279460:ℚ), (13095553/10038840:ℚ), (1730611/1434120:ℚ), (40048/35853:ℚ), (3254/3145:ℚ), (149011/155363:ℚ), (138247/155363:ℚ), (4493191/5437705:ℚ), (13527/17612:ℚ), (233749/327080:ℚ), (653203/981240:ℚ), (2893447/4660890:ℚ), (6112/10545:ℚ), (19807/36556:ℚ), (71/140:ℚ), (1231/2590:ℚ), (6271/14060:ℚ), (2357/5624:ℚ), (490101/1242904:ℚ), (173149/466089:ℚ), (816692/2330445:ℚ), (830749/2509710:ℚ), (3404619/10875410:ℚ), (2424/8177:ℚ), (873291/3107260:ℚ), (127527/478040:ℚ), (1575439/6214520:ℚ), (41/170:ℚ), (82/357:ℚ), (3403/15540:ℚ), (1763/8436:ℚ), (3649/18278:ℚ), (943/4940:ℚ), (19/104:ℚ), (7/40:ℚ)]
}

theorem cut40_0_valid:validCut cut40_0:=by
  refine ⟨by decide,?_,?_,?_,?_⟩
  · unfold checkedFlow
    decide +kernel
  · decide +kernel
  · decide +kernel
  · intro i
    fin_cases i <;> decide +kernel

#print axioms cut40_0_valid

def cut40_1:CutData 40 := {
  cut := 10,
  threshold := [8, 7, 5, 4, 3, 2, 1, 0, 0, 0, 0],
  height := 7, width := 8,
  entries := [(0:ℚ), (58347/11951:ℚ), (26245/8398:ℚ), (300614/155363:ℚ), (711747/621452:ℚ), (7569/11951:ℚ), (435/1406:ℚ), (1305/11951:ℚ), (73881/47804:ℚ), (625825/310726:ℚ), (1179285/621452:ℚ), (235335/155363:ℚ), (659025/621452:ℚ), (15399/23902:ℚ), (15225/47804:ℚ), (0:ℚ), (15/52:ℚ), (135/247:ℚ), (11745/18278:ℚ), (5075/9139:ℚ), (11745/36556:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (12/247:ℚ), (1080/9139:ℚ), (1450/9139:ℚ), (1160/9139:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (63/9139:ℚ), (175/9139:ℚ), (435/18278:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (7/9139:ℚ), (18/9139:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (1/18278:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ)],
  xleft := (404159/478040:ℚ), xright := (100061/119510:ℚ),
  ys := [(182539/119510:ℚ), (3350368/2330445:ℚ), (6308869/4660890:ℚ), (990332/776815:ℚ), (16796201/13982670:ℚ), (221666681/195757380:ℚ), (470879/440895:ℚ), (2168207/2151180:ℚ), (1023779/1075590:ℚ), (107501/119510:ℚ), (424231/466089:ℚ), (786169/932178:ℚ), (223854/286195:ℚ), (3644813/5019420:ℚ), (22017587/32626230:ℚ), (10242593/16313115:ℚ), (76327931/130504920:ℚ), (260759/478040:ℚ), (791397/1553630:ℚ), (81790/171717:ℚ), (29100739/65252460:ℚ), (267493/639730:ℚ), (67411/171717:ℚ), (12041507/32626230:ℚ), (6477871/18643560:ℚ), (6106751/18643560:ℚ), (129334/418285:ℚ), (3178459/10875410:ℚ), (9024607/32626230:ℚ), (17103907/65252460:ℚ), (5623/22610:ℚ), (28976/122655:ℚ), (4188593/18643560:ℚ), (27914923/130504920:ℚ), (6651419/32626230:ℚ), (211535/1087541:ℚ), (808103/4350164:ℚ), (2896958/16313115:ℚ), (1226/7215:ℚ), (19449/119510:ℚ)]
}

theorem cut40_1_valid:validCut cut40_1:=by
  refine ⟨by decide,?_,?_,?_,?_⟩
  · unfold checkedFlow
    decide +kernel
  · decide +kernel
  · decide +kernel
  · intro i
    fin_cases i <;> decide +kernel

#print axioms cut40_1_valid

def extCert40:List (ExtRow 40×ℚ) := [
  (.inl (.strong 0), (74638875/179037296:ℚ)),
  (.inl (.orderedY 0 1), (535324567/447593240:ℚ)),
  (.inl (.strong 1), (74638875/179037296:ℚ)),
  (.inl (.orderedY 1 2), (2057695307/1454678030:ℚ)),
  (.inl (.old 2), (2229102859901/13907885709224:ℚ)),
  (.inl (.strong 2), (868025833191/6953942854612:ℚ)),
  (.inl (.orderedX 2 3), (718353812079/6953942854612:ℚ)),
  (.inl (.orderedY 2 3), (2141844663707/2045277310180:ℚ)),
  (.inl (.orderedX 3 4), (13032827160783/13907885709224:ℚ)),
  (.inl (.deficit 4), (21855851420131059/21418143992204960:ℚ)),
  (.inl (.strong 4), (3207377970017383/128508863953229760:ℚ)),
  (.inl (.orderedX 4 5), (8932699630/12751728951:ℚ)),
  (.inl (.deficit 5), (90527313330101/85901647027560:ℚ)),
  (.inl (.orderedX 5 6), (58466748863459/121693999955710:ℚ)),
  (.inl (.deficit 6), (247831768573219/243387999911420:ℚ)),
  (.inl (.orderedX 6 7), (20581091727039/69539428546120:ℚ)),
  (.inl (.strong 7), (15624179895827/32095120867440:ℚ)),
  (.inl (.orderedX 7 8), (32570729584741/208618285638360:ℚ)),
  (.inl (.strong 8), (40829575470413/88261582385460:ℚ)),
  (.inl (.orderedX 8 9), (1237498537615/19123342850183:ℚ)),
  (.inl (.strong 9), (137457303203795/305973485602928:ℚ)),
  (.inl (.orderedY 9 10), (314335700983/13907885709224:ℚ)),
  (.inl (.deficit 10), (74324109/89518648:ℚ)),
  (.inl (.pair 11), (465198367051/13907885709224:ℚ)),
  (.inl (.strong 11), (10616819812465/27815771418448:ℚ)),
  (.inl (.pair 12), (30804924437579/389420799858272:ℚ)),
  (.inl (.strong 12), (34991365826213/105248864826560:ℚ)),
  (.inl (.orderedX 12 13), (56196504347/7883012142880:ℚ)),
  (.inl (.strong 13), (2737970829331/7883012142880:ℚ)),
  (.inl (.orderedX 13 14), (225047176845/1576602428576:ℚ)),
  (.inl (.old 14), (511347794851/1576602428576:ℚ)),
  (.inl (.pair 15), (253486107463/1130284829310:ℚ)),
  (.inl (.strong 15), (1725850265341/9042278634480:ℚ)),
  (.inl (.deficit 16), (147349099971399/486775999822840:ℚ)),
  (.inl (.pair 16), (128401739579223/486775999822840:ℚ)),
  (.inl (.pair 17), (283479572981/943974143160:ℚ)),
  (.inl (.strong 17), (216788583443/1887948286320:ℚ)),
  (.inl (.pair 18), (70284532959/409055462036:ℚ)),
  (.inl (.old 18), (132703300105/818110924072:ℚ)),
  (.inl (.deficit 19), (44792826563/448040833240:ℚ)),
  (.inl (.pair 19), (1500914399/4110466360:ℚ)),
  (.inl (.mean 20), (66965747437581/381282749087240:ℚ)),
  (.inl (.old 20), (41599930906869/190641374543620:ℚ)),
  (.inl (.mean 21), (283626514254117/1317158587755920:ℚ)),
  (.inl (.old 21), (269987605836331/1317158587755920:ℚ)),
  (.inl (.mean 22), (36071259209049/143169411712600:ℚ)),
  (.inl (.old 22), (3449881100724/17896176464075:ℚ)),
  (.inl (.mean 23), (1390872702065229/4867759998228400:ℚ)),
  (.inl (.old 23), (883551029744407/4867759998228400:ℚ)),
  (.inl (.mean 24), (16528704193213/52154571409590:ℚ)),
  (.inl (.old 24), (107093431425653/625854856915080:ℚ)),
  (.inl (.mean 25), (72124605064001/208618285638360:ℚ)),
  (.inl (.old 25), (12635455391813/78231857114385:ℚ)),
  (.inl (.mean 26), (101084217224317/271471230670430:ℚ)),
  (.inl (.old 26), (497234269161617/3257654768045160:ℚ)),
  (.inl (.mean 27), (431096149900137/1085884922681720:ℚ)),
  (.inl (.old 27), (39206249013229/271471230670430:ℚ)),
  (.inl (.mean 28), (333430914168291/794213473395160:ℚ)),
  (.inl (.old 28), (54329320910769/397106736697580:ℚ)),
  (.inl (.mean 29), (53236562092265691/120720447956064320:ℚ)),
  (.inl (.old 29), (15664425843978623/120720447956064320:ℚ)),
  (.inl (.mean 30), (1517849714164257/3295099075723840:ℚ)),
  (.inl (.old 30), (405984119981821/3295099075723840:ℚ)),
  (.inl (.mean 31), (732653922594183/1529867428014640:ℚ)),
  (.inl (.old 31), (179179965842729/1529867428014640:ℚ)),
  (.inl (.mean 32), (6131614497/12364763255:ℚ)),
  (.inl (.old 32), (11025074823/98918106040:ℚ)),
  (.inl (.mean 33), (354334225551/692426742280:ℚ)),
  (.inl (.old 33), (18380229797/173106685570:ℚ)),
  (.inl (.mean 34), (793459394657/1507046439080:ℚ)),
  (.inl (.old 34), (228893490179/2260569658620:ℚ)),
  (.inl (.mean 35), (7621910921447/17180329405512:ℚ)),
  (.inl (.pair 35), (1660574438431/8590164702756:ℚ)),
  (.inl (.mean 36), (2639167729833/5726776468504:ℚ)),
  (.inl (.pair 36), (264446061903/1431694117126:ℚ)),
  (.inl (.mean 37), (369112030123/773888711960:ℚ)),
  (.inl (.pair 37), (136709946091/773888711960:ℚ)),
  (.inl (.mean 38), (117389617009/238567196920:ℚ)),
  (.inl (.pair 38), (20171033369/119283598460:ℚ)),
  (.inl (.mean 39), (1858024119/3670264568:ℚ)),
  (.inl (.pair 39), (594632175/3670264568:ℚ)),
  (.inr (some cut40_0), (6385529/11189831:ℚ)),
  (.inr (some cut40_1), (4804302/11189831:ℚ))]

theorem extCert40_valid:extCertValid extCert40:=by
  unfold extCert40
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨cut40_0_valid,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨cut40_1_valid,by decide +kernel⟩
  exact ext_valid_nil

theorem extCert40_eq:∀ k,extVector extCert40 k=target (259/33538:ℚ) k:=by
  intro k
  rw [←targetFast_eq]
  rcases k with k|⟨k|⟨k|k⟩⟩ <;> fin_cases k <;> decide +kernel

theorem strong_active_40_sorted {F:ℝ→ℝ}{c:Fin 40→NNReal}{B:ℝ}
    (M:Recurrences F c B univ)(hF:StageShape F)(muB:F 0≤B)
    (bounds:∀ i∈(univ:Finset (Fin 40)),(c i:ℝ)≤B)
    (act:∀ i:Fin 40, B≤F (c i))(sorted:Antitone c):
    33279*M.RB univ≤33538*M.HB univ:=by
  have H:=extended_sorted_bound (by decide : 0<40) (259/33538:ℚ) extCert40 extCert40_valid extCert40_eq M hF muB bounds act sorted
  norm_num at H
  linarith only [H]

#print axioms extCert40_valid
#print axioms extCert40_eq
#print axioms strong_active_40_sorted
end
end StrongAverage
end HeterogeneousSure
end OrderValue
