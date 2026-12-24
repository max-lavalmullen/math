import MathProofs.OrderValueStrongAverage.ExtendedCertificate
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def cut42_0:CutData 42 := {
  cut := 12,
  threshold := [9, 7, 6, 5, 4, 2, 1, 0, 0, 0, 0, 0, 0],
  height := 7, width := 9,
  entries := [(0:ℚ), (13234575/2622893:ℚ), (1154200/374699:ℚ), (733555/403522:ℚ), (2698827/2622893:ℚ), (222807/403522:ℚ), (55680/201761:ℚ), (25230/201761:ℚ), (10005/201761:ℚ), (401498/201761:ℚ), (345440/138047:ℚ), (11916825/5245786:ℚ), (928/533:ℚ), (11745/10127:ℚ), (18792/28823:ℚ), (15225/57646:ℚ), (0:ℚ), (0:ℚ), (1188396/2622893:ℚ), (4483215/5245786:ℚ), (2681514/2622893:ℚ), (9570/10127:ℚ), (258390/374699:ℚ), (20097/57646:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (480271/5245786:ℚ), (597960/2622893:ℚ), (869275/2622893:ℚ), (127600/374699:ℚ), (167475/749398:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (40381/2622893:ℚ), (238975/5245786:ℚ), (191400/2622893:ℚ), (55825/749398:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (132/70889:ℚ), (11880/2622893:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (66/374699:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ)],
  xleft := (1009817/1210566:ℚ), xright := (4363481/5245786:ℚ),
  ys := [(170914/86469:ℚ), (2063908/1124097:ℚ), (1036079/607620:ℚ), (21358135/13489164:ℚ), (347059021/236060370:ℚ), (32228017/23606037:ℚ), (119728577/94424148:ℚ), (79450159/67445820:ℚ), (283997/259407:ℚ), (23164/22755:ℚ), (4258523/4496388:ℚ), (2134823/2421132:ℚ), (69413723/78686790:ℚ), (32139746/39343395:ℚ), (15896771/20983144:ℚ), (999133/1419912:ℚ), (30903349/47212074:ℚ), (201543481/330484518:ℚ), (250755805/440646024:ℚ), (14348225/26978328:ℚ), (117517769/236060370:ℚ), (470819/1008805:ℚ), (6567733/14987960:ℚ), (43230289/104915720:ℚ), (128235463/330484518:ℚ), (604654391/1652422590:ℚ), (326288153/944241480:ℚ), (102848461/314747160:ℚ), (73037233/236060370:ℚ), (989192/3372291:ℚ), (87635941/314747160:ℚ), (582984953/2203230120:ℚ), (46221839/183602510:ℚ), (56602967/236060370:ℚ), (174799/764568:ℚ), (206041739/944241480:ℚ), (781143/3746990:ℚ), (23530337/118030185:ℚ), (1261245413/6609690360:ℚ), (80551561/440646024:ℚ), (2758355/15737358:ℚ), (882305/5245786:ℚ)]
}

theorem cut42_0_valid:validCut cut42_0:=by
  refine ⟨by decide,?_,?_,?_,?_⟩
  · unfold checkedFlow
    decide +kernel
  · decide +kernel
  · decide +kernel
  · intro i
    fin_cases i <;> decide +kernel

#print axioms cut42_0_valid

def cut42_1:CutData 42 := {
  cut := 11,
  threshold := [8, 7, 6, 5, 3, 2, 1, 0, 0, 0, 0, 0],
  height := 7, width := 8,
  entries := [(0:ℚ), (6223219/1210566:ℚ), (1338580/414141:ℚ), (123140525/62949432:ℚ), (1798/1599:ℚ), (24273/40508:ℚ), (8091/28823:ℚ), (22475/230584:ℚ), (9420169/5245786:ℚ), (6140046/2622893:ℚ), (46326555/20983144:ℚ), (4618163/2622893:ℚ), (49445/40508:ℚ), (267003/374699:ℚ), (69223/230584:ℚ), (0:ℚ), (69740/191919:ℚ), (14888401/20983144:ℚ), (2317095/2622893:ℚ), (26947525/31474716:ℚ), (247225/374699:ℚ), (1038345/2997592:ℚ), (0:ℚ), (0:ℚ), (3965159/62949432:ℚ), (1251811/7868679:ℚ), (7408225/31474716:ℚ), (1977800/7868679:ℚ), (1730575/8992776:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (33/3731:ℚ), (1705/70889:ℚ), (76725/2622893:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (11/10127:ℚ), (1023/374699:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (33/374699:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ)],
  xleft := (4389407/5245786:ℚ), xright := (1009817/1210566:ℚ),
  ys := [(2140682/1124097:ℚ), (666316/374699:ℚ), (111919169/67445820:ℚ), (6958061/4496388:ℚ), (37829509/26228930:ℚ), (31716457/23606037:ℚ), (39379019/31474716:ℚ), (671427/576460:ℚ), (3656233/3372291:ℚ), (5672788/5620485:ℚ), (1408681/1498796:ℚ), (2134823/2421132:ℚ), (10204291/12424230:ℚ), (90372718/118030185:ℚ), (44973031/62949432:ℚ), (24293/36408:ℚ), (14725168/23606037:ℚ), (68901862/118030185:ℚ), (3148781/5757570:ℚ), (24215911/47212074:ℚ), (3789529/7868679:ℚ), (21373361/47212074:ℚ), (57470993/134891640:ℚ), (42117261/104915720:ℚ), (458435/1210566:ℚ), (456377/1276002:ℚ), (31933697/94424148:ℚ), (151153703/472120740:ℚ), (5509907/18158490:ℚ), (107879/374699:ℚ), (51646241/188848296:ℚ), (2584801/9939384:ℚ), (9739589/39343395:ℚ), (9280871/39343395:ℚ), (279556/1242423:ℚ), (5071382/23606037:ℚ), (692374/3372291:ℚ), (3566183/18158490:ℚ), (59180273/314747160:ℚ), (34024373/188848296:ℚ), (8157379/47212074:ℚ), (200749/1210566:ℚ)]
}

theorem cut42_1_valid:validCut cut42_1:=by
  refine ⟨by decide,?_,?_,?_,?_⟩
  · unfold checkedFlow
    decide +kernel
  · decide +kernel
  · decide +kernel
  · intro i
    fin_cases i <;> decide +kernel

#print axioms cut42_1_valid

def cut42_2:CutData 42 := {
  cut := 11,
  threshold := [9, 7, 6, 5, 3, 2, 1, 0, 0, 0, 0, 0],
  height := 7, width := 9,
  entries := [(0:ℚ), (6304129/1210566:ℚ), (25958935/7868679:ℚ), (3106045/1535352:ℚ), (9373873/7868679:ℚ), (6987927/10491572:ℚ), (70122/201761:ℚ), (265205/1614088:ℚ), (13485/201761:ℚ), (9420169/5245786:ℚ), (6140046/2622893:ℚ), (46326555/20983144:ℚ), (4618163/2622893:ℚ), (49445/40508:ℚ), (267003/374699:ℚ), (69223/230584:ℚ), (0:ℚ), (0:ℚ), (69740/191919:ℚ), (14888401/20983144:ℚ), (2317095/2622893:ℚ), (26947525/31474716:ℚ), (247225/374699:ℚ), (1038345/2997592:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (3965159/62949432:ℚ), (1251811/7868679:ℚ), (7408225/31474716:ℚ), (1977800/7868679:ℚ), (1730575/8992776:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (33/3731:ℚ), (1705/70889:ℚ), (76725/2622893:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (11/10127:ℚ), (1023/374699:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (33/374699:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ)],
  xleft := (4389407/5245786:ℚ), xright := (1007207/1210566:ℚ),
  ys := [(2140682/1124097:ℚ), (666316/374699:ℚ), (111919169/67445820:ℚ), (6958061/4496388:ℚ), (37829509/26228930:ℚ), (31716457/23606037:ℚ), (39379019/31474716:ℚ), (671427/576460:ℚ), (3656233/3372291:ℚ), (5672788/5620485:ℚ), (1408681/1498796:ℚ), (2322743/2421132:ℚ), (11018611/12424230:ℚ), (96904828/118030185:ℚ), (2521885/3313128:ℚ), (1140787/1614088:ℚ), (108606616/165242259:ℚ), (1051513/1717695:ℚ), (134804717/236060370:ℚ), (125950291/236060370:ℚ), (1033871/2070705:ℚ), (22092521/47212074:ℚ), (4557653/10376280:ℚ), (15960409/38653160:ℚ), (16470761/42369810:ℚ), (86517103/236060370:ℚ), (4667591/13489164:ℚ), (154446967/472120740:ℚ), (5623363/18158490:ℚ), (3849551/13114465:ℚ), (141636367/508437720:ℚ), (18415687/69575688:ℚ), (1981177/7868679:ℚ), (99298/414141:ℚ), (26978552/118030185:ℚ), (1980406/9079245:ℚ), (4918538/23606037:ℚ), (25322881/127109430:ℚ), (420065111/2203230120:ℚ), (259313/1419912:ℚ), (8265955/47212074:ℚ), (203359/1210566:ℚ)]
}

theorem cut42_2_valid:validCut cut42_2:=by
  refine ⟨by decide,?_,?_,?_,?_⟩
  · unfold checkedFlow
    decide +kernel
  · decide +kernel
  · decide +kernel
  · intro i
    fin_cases i <;> decide +kernel

#print axioms cut42_2_valid

def extCert42:List (ExtRow 42×ℚ) := [
  (.inl (.strong 0), (723198525079/1728745404009:ℚ)),
  (.inl (.orderedY 0 1), (26272260544025/20744944848108:ℚ)),
  (.inl (.strong 1), (723198525079/1728745404009:ℚ)),
  (.inl (.orderedY 1 2), (6874783605835/4609987744024:ℚ)),
  (.inl (.deficit 2), (1446397050158/1728745404009:ℚ)),
  (.inl (.orderedY 2 3), (7095293035447/5186236212027:ℚ)),
  (.inl (.deficit 3), (768842047844021308972489/3354507593852103418766400:ℚ)),
  (.inl (.strong 3), (2037788631970664141904311/6709015187704206837532800:ℚ)),
  (.inl (.orderedY 3 4), (3237079110182/2881242340015:ℚ)),
  (.inl (.strong 4), (723198525079/1728745404009:ℚ)),
  (.inl (.orderedY 4 5), (5883472709195/6914981616036:ℚ)),
  (.inl (.deficit 5), (141185195834593/580858455747024:ℚ)),
  (.inl (.orderedX 5 6), (344804213018495/580858455747024:ℚ)),
  (.inl (.deficit 6), (1841789569224469/1742575367241072:ℚ)),
  (.inl (.orderedX 6 7), (11617701721255/31117417272162:ℚ)),
  (.inl (.strong 7), (157046115086771/311174172721620:ℚ)),
  (.inl (.orderedX 7 8), (30427025374/151644333685:ℚ)),
  (.inl (.strong 8), (33090796210913/69149816160360:ℚ)),
  (.inl (.orderedX 8 9), (2774506577519/34574908080180:ℚ)),
  (.inl (.strong 9), (187402618448449/414898896962160:ℚ)),
  (.inl (.orderedX 9 10), (562413407125/41489889696216:ℚ)),
  (.inl (.deficit 10), (35275942610917/41489889696216:ℚ)),
  (.inl (.strong 11), (56128927424947/134664834291778:ℚ)),
  (.inl (.orderedY 11 12), (15266445136373/1750642845793114:ℚ)),
  (.inl (.pair 12), (21711894359930477/315115712242760520:ℚ)),
  (.inl (.strong 12), (16864463477465657/48479340345040080:ℚ)),
  (.inl (.pair 13), (4035940054492376543/36553422620160220320:ℚ)),
  (.inl (.strong 13), (11198445153268664167/36553422620160220320:ℚ)),
  (.inl (.pair 14), (8143056480892364789/51784015378560312120:ℚ)),
  (.inl (.strong 14), (689178934877048353/2655590532233862160:ℚ)),
  (.inl (.pair 15), (7638899160333415679/38045399053636147680:ℚ)),
  (.inl (.strong 15), (402647586739475707939/1864224553628171236320:ℚ)),
  (.inl (.deficit 16), (1032797441998422062/2940487021258856433:ℚ)),
  (.inl (.pair 16), (351718204174056852953/1458481562544392790768:ℚ)),
  (.inl (.pair 17), (161203395768932511383/578762524819203488400:ℚ)),
  (.inl (.strong 17), (243925924859605589/1764519892741474050:ℚ)),
  (.inl (.pair 18), (811870763632601322523/7676218750233646267200:ℚ)),
  (.inl (.old 18), (2387350129997217226577/11514328125350469400800:ℚ)),
  (.inl (.deficit 19), (235927630458973266001/1644904017907209914400:ℚ)),
  (.inl (.pair 19), (1135167038239520397899/3289808035814419828800:ℚ)),
  (.inl (.pair 20), (787303892723595522103/2101821800659212668400:ℚ)),
  (.inl (.strong 20), (44336628361332159361/1050910900329606334200:ℚ)),
  (.inl (.deficit 21), (18800174118843308039/630546540197763800520:ℚ)),
  (.inl (.pair 21), (63348264443614074557/157636635049440950130:ℚ)),
  (.inl (.mean 22), (1076592265944437869/4809660871073713200:ℚ)),
  (.inl (.old 22), (7959524712265840577/39164381378743093200:ℚ)),
  (.inl (.mean 23), (110366189943587200757/426456597235202570400:ℚ)),
  (.inl (.old 23), (245102798237503749143/1279369791705607711200:ℚ)),
  (.inl (.mean 24), (39906969139157869453/137075334825600826200:ℚ)),
  (.inl (.old 24), (9293864989881241984/51403250559600309825:ℚ)),
  (.inl (.mean 25), (47394198142275977581/147619591350647043600:ℚ)),
  (.inl (.old 25), (983485870965321565997/5757164062675234700400:ℚ)),
  (.inl (.mean 26), (16998437637312681247/48737896826880293760:ℚ)),
  (.inl (.old 26), (1243504714914917227/7695457393717941120:ℚ)),
  (.inl (.mean 27), (28019035556960426221/126531078300554608800:ℚ)),
  (.inl (.pair 27), (1006847206458008123027/3289808035814419828800:ℚ)),
  (.inl (.mean 28), (2951227218787151677/7409477558140585200:ℚ)),
  (.inl (.old 28), (17045767288755856943/117493144136229279600:ℚ)),
  (.inl (.mean 29), (7881404663271133171/18745344933415497600:ℚ)),
  (.inl (.old 29), (11185208386772867953/81229828044800489600:ℚ)),
  (.inl (.mean 30), (4389789151489787057087/7676218750233646267200:ℚ)),
  (.inl (.strong 30), (2008652635769850041113/15352437500467292534400:ℚ)),
  (.inl (.mean 31), (81705329302033135607/177545195583635355840:ℚ)),
  (.inl (.old 31), (464000889013518819031/3728449107256342472640:ℚ)),
  (.inl (.mean 32), (60802669258116570873/127188809701727082400:ℚ)),
  (.inl (.old 32), (2577220651365901608539/21749286458995331090400:ℚ)),
  (.inl (.mean 33), (12916634905016089159/26109587585828728800:ℚ)),
  (.inl (.old 33), (88090195935274229/779945006120061600:ℚ)),
  (.inl (.mean 34), (13802484201299929282079/27049532738918563036800:ℚ)),
  (.inl (.old 34), (282077609876980998991/2617696716669538358400:ℚ)),
  (.inl (.mean 35), (29969358807490896850891/57104569115494744188800:ℚ)),
  (.inl (.old 35), (243727623310019037031/2368392267462915657600:ℚ)),
  (.inl (.mean 36), (1121853685528068668711/2083545089349132558240:ℚ)),
  (.inl (.old 36), (1525722650512878343/15510261211035726240:ℚ)),
  (.inl (.mean 37), (211556489770792586843/383810937511682313360:ℚ)),
  (.inl (.old 37), (3495664502973847357/37142993952743449680:ℚ)),
  (.inl (.mean 38), (88620430397496789959/187336290928321129140:ℚ)),
  (.inl (.pair 38), (622414912276994261/3453203519416057680:ℚ)),
  (.inl (.mean 39), (1280027759904096564917/2622708072996495807960:ℚ)),
  (.inl (.pair 39), (3653655312135535391/21150871556423353290:ℚ)),
  (.inl (.mean 40), (15178768291733817539/30226868705132489880:ℚ)),
  (.inl (.pair 40), (65107647087161373629/392949293166722368440:ℚ)),
  (.inl (.mean 41), (465613249089318875/903331708429246824:ℚ)),
  (.inl (.pair 41), (146011492632708/918020028891511:ℚ)),
  (.inr (some cut42_0), (72354761/2497544728:ℚ)),
  (.inr (some cut42_1), (2478141953761/3484074895560:ℚ)),
  (.inr (some cut42_2), (226249512551/871018723890:ℚ))]

theorem extCert42_valid:extCertValid extCert42:=by
  unfold extCert42
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨by unfold extValid; decide +kernel,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨cut42_0_valid,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨cut42_1_valid,by decide +kernel⟩
  apply ext_valid_cons
  · exact ⟨cut42_2_valid,by decide +kernel⟩
  exact ext_valid_nil

theorem extCert42_eq:∀ k,extVector extCert42 k=target (338913915439/45745262998392:ℚ) k:=by
  intro k
  rw [←targetFast_eq]
  rcases k with k|⟨k|⟨k|k⟩⟩ <;> fin_cases k <;> decide +kernel

theorem strong_active_42_sorted {F:ℝ→ℝ}{c:Fin 42→NNReal}{B:ℝ}
    (M:Recurrences F c B univ)(hF:StageShape F)(muB:F 0≤B)
    (bounds:∀ i∈(univ:Finset (Fin 42)),(c i:ℝ)≤B)
    (act:∀ i:Fin 42, B≤F (c i))(sorted:Antitone c):
    45406349082953*M.RB univ≤45745262998392*M.HB univ:=by
  have H:=extended_sorted_bound (by decide : 0<42) (338913915439/45745262998392:ℚ) extCert42 extCert42_valid extCert42_eq M hF muB bounds act sorted
  norm_num at H
  linarith only [H]

#print axioms extCert42_valid
#print axioms extCert42_eq
#print axioms strong_active_42_sorted
end
end StrongAverage
end HeterogeneousSure
end OrderValue
