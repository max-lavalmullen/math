import MathProofs.OrderValueStrongAverage.ExtendedCertificate
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def cut41_0:CutData 41 := {
  cut := 2,
  threshold := [8, 7, 6],
  height := 3, width := 8,
  entries := [(0:ℚ), (273/41:ℚ), (2223/410:ℚ), (703/164:ℚ), (666/205:ℚ), (189/82:ℚ), (119/82:ℚ), (561/820:ℚ), (14/41:ℚ), (117/205:ℚ), (57/82:ℚ), (148/205:ℚ), (27/41:ℚ), (21/41:ℚ), (119/410:ℚ), (0:ℚ), (3/410:ℚ), (3/164:ℚ), (6/205:ℚ), (3/82:ℚ), (3/82:ℚ), (21/820:ℚ), (0:ℚ), (0:ℚ)],
  xleft := (34/41:ℚ), xright := (34/41:ℚ),
  ys := [(84/41:ℚ), (777/410:ℚ), (1869/1066:ℚ), (82152/50635:ℚ), (2813607/1873495:ℚ), (2084271/1498796:ℚ), (1524331/1183260:ℚ), (1032437/864690:ℚ), (478723/432345:ℚ), (148078/144115:ℚ), (357518/374699:ℚ), (332252/374699:ℚ), (1545152/1873495:ℚ), (442601/576460:ℚ), (21707/30340:ℚ), (78967/118326:ℚ), (3502534/5620485:ℚ), (6548423/11240970:ℚ), (2042857/3746990:ℚ), (50372/98605:ℚ), (727/1517:ℚ), (13657/30340:ℚ), (244027/576460:ℚ), (298711/749398:ℚ), (11417/30381:ℚ), (20987/59163:ℚ), (144949/432345:ℚ), (9144/28823:ℚ), (13734/45695:ℚ), (2136393/7493980:ℚ), (405741/1498796:ℚ), (964299/3746990:ℚ), (458856/1873495:ℚ), (7/30:ℚ), (247/1110:ℚ), (448/2109:ℚ), (1855/9139:ℚ), (959/4940:ℚ), (1981/10660:ℚ), (73/410:ℚ), (7/41:ℚ)]
}

theorem cut41_0_valid:validCut cut41_0:=by
  refine ⟨by decide,?_,?_,?_,?_⟩
  · unfold checkedFlow
    decide +kernel
  · decide +kernel
  · decide +kernel
  · intro i
    fin_cases i <;> decide +kernel

#print axioms cut41_0_valid

def cut41_1:CutData 41 := {
  cut := 8,
  threshold := [8, 7, 5, 4, 3, 2, 1, 0, 0],
  height := 7, width := 8,
  entries := [(0:ℚ), (2007302/374699:ℚ), (20745472/5620485:ℚ), (13840508/5620485:ℚ), (226424/144115:ℚ), (276892/295815:ℚ), (553784/1124097:ℚ), (356004/1873495:ℚ), (168208/137085:ℚ), (9680506/5620485:ℚ), (657184/374699:ℚ), (8533184/5620485:ℚ), (1298528/1124097:ℚ), (1424016/1873495:ℚ), (2215136/5620485:ℚ), (0:ℚ), (7/41:ℚ), (924/2665:ℚ), (22176/50635:ℚ), (152768/374699:ℚ), (95480/374699:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (56/2665:ℚ), (2772/50635:ℚ), (29568/374699:ℚ), (76384/1124097:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (21/10127:ℚ), (2310/374699:ℚ), (3080/374699:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (56/374699:ℚ), (154/374699:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (7/1124097:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ)],
  xleft := (116059/137085:ℚ), xright := (941615/1124097:ℚ),
  ys := [(8784328/5620485:ℚ), (16609061/11240970:ℚ), (7854259/5620485:ℚ), (14863919/11240970:ℚ), (7036138/5620485:ℚ), (26661437/22481940:ℚ), (12636491/11240970:ℚ), (23973901/22481940:ℚ), (18076226/16861455:ℚ), (16759057/16861455:ℚ), (797377/864690:ℚ), (144372481/168614550:ℚ), (67082227/84307275:ℚ), (16638899/22481940:ℚ), (15491561/22481940:ℚ), (721910/1124097:ℚ), (16838801/28102425:ℚ), (94371599/168614550:ℚ), (1765058/3372291:ℚ), (5508703/11240970:ℚ), (7746196/16861455:ℚ), (145415887/337229100:ℚ), (45554971/112409700:ℚ), (164878/432345:ℚ), (2019584/5620485:ℚ), (1905334/5620485:ℚ), (35593/111150:ℚ), (51068089/168614550:ℚ), (1611983/5620485:ℚ), (18339853/67445820:ℚ), (17408447/67445820:ℚ), (186298/759525:ℚ), (2185913/9367475:ℚ), (832733/3746990:ℚ), (1190869/5620485:ℚ), (6819013/33722910:ℚ), (1252706/6485175:ℚ), (20762161/112409700:ℚ), (11922337/67445820:ℚ), (2855102/16861455:ℚ), (182482/1124097:ℚ)]
}

theorem cut41_1_valid:validCut cut41_1:=by
  refine ⟨by decide,?_,?_,?_,?_⟩
  · unfold checkedFlow
    decide +kernel
  · decide +kernel
  · decide +kernel
  · intro i
    fin_cases i <;> decide +kernel

#print axioms cut41_1_valid

def extCert41:List (ExtRow 41×ℚ) := [
  (.inl (.deficit 0), (1315471326262677/4094354885932025:ℚ)),
  (.inl (.strong 0), (140989868657798071/548643554714891350:ℚ)),
  (.inl (.orderedY 0 1), (592349589916/481549855425:ℚ)),
  (.inl (.deficit 1), (26814205502/32103323695:ℚ)),
  (.inl (.orderedY 1 2), (466204057151/321033236950:ℚ)),
  (.inl (.orderedX 2 3), (26814205502/32103323695:ℚ)),
  (.inl (.orderedY 2 3), (5262571484569/10433580200875:ℚ)),
  (.inl (.deficit 3), (53628411004/32103323695:ℚ)),
  (.inl (.orderedY 3 4), (132157581714179/118942814289975:ℚ)),
  (.inl (.strong 4), (13407102751/32103323695:ℚ)),
  (.inl (.orderedY 4 5), (251096003561912/293392275248605:ℚ)),
  (.inl (.strong 5), (13407102751/32103323695:ℚ)),
  (.inl (.orderedY 5 6), (3607975002393297/5867845504972100:ℚ)),
  (.inl (.strong 6), (13407102751/32103323695:ℚ)),
  (.inl (.orderedY 6 7), (828918931092047/2031177290182650:ℚ)),
  (.inl (.strong 7), (14909827109507/50526798263250:ℚ)),
  (.inl (.orderedX 7 8), (6800337192721/27748323636375:ℚ)),
  (.inl (.strong 8), (18078727449398861/37238250320015250:ℚ)),
  (.inl (.orderedX 8 9), (131893697633612/1241275010667175:ℚ)),
  (.inl (.old 9), (3717237365748/1466961376243025:ℚ)),
  (.inl (.strong 9), (8785390859429897/19363890166407930:ℚ)),
  (.inl (.orderedX 9 10), (103051883734471/4400884128729075:ℚ)),
  (.inl (.strong 10), (3765295275527821/8801768257458150:ℚ)),
  (.inl (.pair 11), (45459530433332/1466961376243025:ℚ)),
  (.inl (.strong 11), (564914368198893/1466961376243025:ℚ)),
  (.inl (.pair 12), (1814565609241972/22004420643645375:ℚ)),
  (.inl (.strong 12), (7341042870241403/22004420643645375:ℚ)),
  (.inl (.pair 13), (221424903817736/1692647741818875:ℚ)),
  (.inl (.strong 13), (482852671527139/1692647741818875:ℚ)),
  (.inl (.pair 14), (35540961415903/201929906041550:ℚ)),
  (.inl (.strong 14), (48478117748047/201929906041550:ℚ)),
  (.inl (.deficit 15), (4677646453427773/11812899503430675:ℚ)),
  (.inl (.pair 15), (5152585808754377/23625799006861350:ℚ)),
  (.inl (.deficit 16), (4195721569501294/13202652386187225:ℚ)),
  (.inl (.pair 16), (3395504302939378/13202652386187225:ℚ)),
  (.inl (.deficit 17), (5397778019049437/22004420643645375:ℚ)),
  (.inl (.pair 17), (12913438939917313/44008841287290750:ℚ)),
  (.inl (.deficit 18), (3920782446469133/22004420643645375:ℚ)),
  (.inl (.pair 18), (14390434512497617/44008841287290750:ℚ)),
  (.inl (.deficit 19), (295764602517454/2547880285053675:ℚ)),
  (.inl (.pair 19), (912240785839348/2547880285053675:ℚ)),
  (.inl (.strong 20), (669273228248203/3005192131088950:ℚ)),
  (.inl (.orderedX 20 21), (581128361662347/1502596065544475:ℚ)),
  (.inl (.mean 21), (7099527537689377/12020768524355800:ℚ)),
  (.inl (.old 21), (686610188626709/3278391415733400:ℚ)),
  (.inl (.mean 22), (5431341621352563/22568636557585000:ℚ)),
  (.inl (.old 22), (13349393721177437/67705909672755000:ℚ)),
  (.inl (.mean 23), (40295631669605053/146696137624302500:ℚ)),
  (.inl (.old 23), (27259716018946649/146696137624302500:ℚ)),
  (.inl (.mean 24), (218495527215259/713656885739850:ℚ)),
  (.inl (.old 24), (375381779562041/2140970657219550:ℚ)),
  (.inl (.mean 25), (232986800220082/694876441378275:ℚ)),
  (.inl (.old 25), (345262156378868/2084629324134825:ℚ)),
  (.inl (.mean 26), (1185504728353569/3272452300849825:ℚ)),
  (.inl (.old 26), (1537701896313281/9817356902549475:ℚ)),
  (.inl (.mean 27), (6336592087446339/16362261504249125:ℚ)),
  (.inl (.old 27), (7279441035887911/49086784512747375:ℚ)),
  (.inl (.mean 28), (93329891106441622/227379013317668875:ℚ)),
  (.inl (.old 28), (2338683352915808/16637488779341625:ℚ)),
  (.inl (.mean 29), (314323130851935961/727612842616540400:ℚ)),
  (.inl (.old 29), (97055925530410413/727612842616540400:ℚ)),
  (.inl (.mean 30), (116701273372639207/258185202218772400:ℚ)),
  (.inl (.old 30), (98150338945903993/774555606656317200:ℚ)),
  (.inl (.mean 31), (516414278566153359/1097287109429782700:ℚ)),
  (.inl (.old 31), (396705073787655241/3291861328289348100:ℚ)),
  (.inl (.mean 32), (1484059699381823/3041261389772125:ℚ)),
  (.inl (.old 32), (14305705030941169/124691716980657125:ℚ)),
  (.inl (.mean 33), (4855491623203/9630997108500:ℚ)),
  (.inl (.old 33), (77049925117/704707105500:ℚ)),
  (.inl (.mean 34), (37007132609371/71269378602900:ℚ)),
  (.inl (.old 34), (543913480069/5214832580700:ℚ)),
  (.inl (.mean 35), (60187907017179/112843182787925:ℚ)),
  (.inl (.old 35), (822335846231/8256818252775:ℚ)),
  (.inl (.mean 36), (1986560970960692/4400884128729075:ℚ)),
  (.inl (.pair 36), (20435151473569/107338637286075:ℚ)),
  (.inl (.mean 37), (556543425347959/1189428142899750:ℚ)),
  (.inl (.pair 37), (10567124047501/58020885019500:ℚ)),
  (.inl (.mean 38), (10087049459403/20867160401750:ℚ)),
  (.inl (.pair 38), (7277784072097/41734320803500:ℚ)),
  (.inl (.mean 39), (239780746921/481549855425:ℚ)),
  (.inl (.pair 39), (160946180729/963099710850:ℚ)),
  (.inl (.mean 40), (246364214192/481549855425:ℚ)),
  (.inl (.pair 40), (77181356729/481549855425:ℚ)),
  (.inr (some cut41_0), (102644923/156601579:ℚ)),
  (.inr (some cut41_1), (53956656/156601579:ℚ))]

theorem extCert41_valid:extCertValid extCert41:=by
  unfold extCert41
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨cut41_0_valid,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨cut41_1_valid,by decide +kernel⟩
  exact ext_valid_nil

theorem extCert41_eq:∀ k,extVector extCert41 k=target (38/5025:ℚ) k:=by
  intro k
  rw [←targetFast_eq]
  rcases k with k|⟨k|⟨k|k⟩⟩ <;> fin_cases k <;> decide +kernel

theorem strong_active_41_sorted {F:ℝ→ℝ}{c:Fin 41→NNReal}{B:ℝ}
    (M:Recurrences F c B univ)(hF:StageShape F)(muB:F 0≤B)
    (bounds:∀ i∈(univ:Finset (Fin 41)),(c i:ℝ)≤B)
    (act:∀ i:Fin 41, B≤F (c i))(sorted:Antitone c):
    4987*M.RB univ≤5025*M.HB univ:=by
  have H:=extended_sorted_bound (by decide : 0<41) (38/5025:ℚ) extCert41 extCert41_valid extCert41_eq M hF muB bounds act sorted
  norm_num at H
  linarith only [H]

#print axioms extCert41_valid
#print axioms extCert41_eq
#print axioms strong_active_41_sorted
end
end StrongAverage
end HeterogeneousSure
end OrderValue
