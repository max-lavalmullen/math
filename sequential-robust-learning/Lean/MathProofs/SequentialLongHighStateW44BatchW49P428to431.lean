import MathProofs.SequentialLongHighStateW44Literals


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P428
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨21,by decide⟩,⟨4,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨288314078512679209954419320633270102027,288314078512679209954419320633270102028⟩,⟨1585727431819735654749306263482985561148,1585727431819735654749306263482985561154⟩,⟨637462427591533733209221117920160195581,637750741670046412419175537240793465687⟩,⟨576628157025358419908838641266540204054,576628157025358419908838641266540204056⟩⟩
def K : DyadicBox := ⟨2142904243729981356279501687269611174461,2146309010013268597266560753460077060452⟩
def obs : Array DyadicBox := #[⟨538624421627442790043556847164582,544288070376918299266502257766897⟩,⟨2987659762421418634538428997875014,3015558120062162688188519686394731⟩,⟨12524117145012752885867223529589326,12626096970354189503618576638419453⟩,⟨33789200720683106424791284865794831,34015793678950572936772866849650556⟩,⟨51543714926676869025075697972425576,51796381494155756114339152842060517⟩,⟨36897302133178586013357372516595493,37004488606127269539391325926450314⟩,⟨11095452733375710845749282829727138,11109398479447636580246013491473733⟩,⟨1550868698116189016525320211168229,1551327723999695613495686769850190⟩,⟨128727832076463240202376852514773,128764274260407505882232158478268⟩,⟨7735910998466397759934231524354,7741724405630426237546241930589⟩]
def chunk (j : Fin 10) : DyadicBox := obs[j.val]?.getD (integer 0)
theorem checked_T : shiftAffineDataW41 A B (highTimeBoxW44 p) = T := by decide +kernel
theorem checked_K : longHighCoeffW44 B W p = some K := by decide +kernel

theorem checked00 :
    longHighChunkW44 T K ObsCacheN10W40.table 0 = some (chunk 0) := by decide +kernel

theorem checked01 :
    longHighChunkW44 T K ObsCacheN10W40.table 1 = some (chunk 1) := by decide +kernel

theorem checked02 :
    longHighChunkW44 T K ObsCacheN10W40.table 2 = some (chunk 2) := by decide +kernel

theorem checked03 :
    longHighChunkW44 T K ObsCacheN10W40.table 3 = some (chunk 3) := by decide +kernel

theorem checked04 :
    longHighChunkW44 T K ObsCacheN10W40.table 4 = some (chunk 4) := by decide +kernel

theorem checked05 :
    longHighChunkW44 T K ObsCacheN10W40.table 5 = some (chunk 5) := by decide +kernel

theorem checked06 :
    longHighChunkW44 T K ObsCacheN10W40.table 6 = some (chunk 6) := by decide +kernel

theorem checked07 :
    longHighChunkW44 T K ObsCacheN10W40.table 7 = some (chunk 7) := by decide +kernel

theorem checked08 :
    longHighChunkW44 T K ObsCacheN10W40.table 8 = some (chunk 8) := by decide +kernel

theorem checked09 :
    longHighChunkW44 T K ObsCacheN10W40.table 9 = some (chunk 9) := by decide +kernel

theorem allChunks (j : Fin 10) :
    longHighChunkW44 T K ObsCacheN10W40.table j = some (chunk j) := by
  fin_cases j
  · exact checked00
  · exact checked01
  · exact checked02
  · exact checked03
  · exact checked04
  · exact checked05
  · exact checked06
  · exact checked07
  · exact checked08
  · exact checked09

theorem cert :
    ∃ K, longHighCoeffW44 B W p = some K ∧
      longHighRowW44 (shiftAffineDataW41 A B (highTimeBoxW44 p)) K ObsCacheN10W40.table p = some (row p) := by
  refine ⟨K,checked_K,?_⟩
  rw [checked_T,longHighRow_from_chunks_w44 _ _ _ _ _ allChunks]
  decide +kernel

#print axioms cert
end MathProofs.SequentialRobustLearning.LongHighStateW44.P428


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P429
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨21,by decide⟩,⟨4,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨296971592591334947202585004149371221677,296971592591334947202585004149371221678⟩,⟨1633343759252342209614217522821541719223,1633343759252342209614217522821541719229⟩,⟨656604191219441568264915444174259771127,656901162812032903212118029178409142353⟩,⟨593943185182669894405170008298742443354,593943185182669894405170008298742443356⟩⟩
def K : DyadicBox := ⟨2384821019489163327738117286998888250476,2388841328807634232074806031519498459248⟩
def obs : Array DyadicBox := #[⟨246807778176967268378986434751980,249567308582466497538899311684162⟩,⟨1478950065784560605886370511377364,1493730445532656376224647726412329⟩,⟨6710865023402114215867232292848746,6769963482425555165803734073658179⟩,⟨19963740537831220187524464989992016,20111493058775200464809061749276655⟩,⟨34658320717783541857359086801432872,34852705452299084059065202103224019⟩,⟨28917096370914560966542807757597298,29018368841484448983628683563939977⟩,⟨9918927521231733692902719364695096,9935015193981607431844949314967606⟩,⟨1479279088468692340591898569978327,1479965449833809936134445383515209⟩,⟨122673732322290628389468537206935,122693310826359676053884516254755⟩,⟨7181035703695299263092988393796,7185872084100315356777986875699⟩]
def chunk (j : Fin 10) : DyadicBox := obs[j.val]?.getD (integer 0)
theorem checked_T : shiftAffineDataW41 A B (highTimeBoxW44 p) = T := by decide +kernel
theorem checked_K : longHighCoeffW44 B W p = some K := by decide +kernel

theorem checked00 :
    longHighChunkW44 T K ObsCacheN10W40.table 0 = some (chunk 0) := by decide +kernel

theorem checked01 :
    longHighChunkW44 T K ObsCacheN10W40.table 1 = some (chunk 1) := by decide +kernel

theorem checked02 :
    longHighChunkW44 T K ObsCacheN10W40.table 2 = some (chunk 2) := by decide +kernel

theorem checked03 :
    longHighChunkW44 T K ObsCacheN10W40.table 3 = some (chunk 3) := by decide +kernel

theorem checked04 :
    longHighChunkW44 T K ObsCacheN10W40.table 4 = some (chunk 4) := by decide +kernel

theorem checked05 :
    longHighChunkW44 T K ObsCacheN10W40.table 5 = some (chunk 5) := by decide +kernel

theorem checked06 :
    longHighChunkW44 T K ObsCacheN10W40.table 6 = some (chunk 6) := by decide +kernel

theorem checked07 :
    longHighChunkW44 T K ObsCacheN10W40.table 7 = some (chunk 7) := by decide +kernel

theorem checked08 :
    longHighChunkW44 T K ObsCacheN10W40.table 8 = some (chunk 8) := by decide +kernel

theorem checked09 :
    longHighChunkW44 T K ObsCacheN10W40.table 9 = some (chunk 9) := by decide +kernel

theorem allChunks (j : Fin 10) :
    longHighChunkW44 T K ObsCacheN10W40.table j = some (chunk j) := by
  fin_cases j
  · exact checked00
  · exact checked01
  · exact checked02
  · exact checked03
  · exact checked04
  · exact checked05
  · exact checked06
  · exact checked07
  · exact checked08
  · exact checked09

theorem cert :
    ∃ K, longHighCoeffW44 B W p = some K ∧
      longHighRowW44 (shiftAffineDataW41 A B (highTimeBoxW44 p)) K ObsCacheN10W40.table p = some (row p) := by
  refine ⟨K,checked_K,?_⟩
  rw [checked_T,longHighRow_from_chunks_w44 _ _ _ _ _ allChunks]
  decide +kernel

#print axioms cert
end MathProofs.SequentialRobustLearning.LongHighStateW44.P429


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P430
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨21,by decide⟩,⟨5,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨287563563799229547466568695378225431198,287563563799229547466568695378225431199⟩,⟨1581599600895762511066127824580239871589,1581599600895762511066127824580239871595⟩,⟨635803039560096529448583385481256428378,636090603123895758996049954176634653813⟩,⟨575127127598459094933137390756450862396,575127127598459094933137390756450862398⟩⟩
def K : DyadicBox := ⟨2123442525868872242484731413104738296687,2126798814280270822203219688823143626407⟩
def obs : Array DyadicBox := #[⟨575609962372508913999767294517714,581629746696441423241637613022688⟩,⟨3171210439872399803848401455862245,3200644372336954046860394781001138⟩,⟨13200431477960375032058999077812539,13307163945970460210748773309674798⟩,⟨35303811916188890308970516780332048,35538452902349933004880355014037647⟩,⟨53241303903831786545298278576042052,53499120376133300170847693936994125⟩,⟨37618095351694706758782296770871605,37725550404414640504814746479985265⟩,⟨11192843813719988330865862962317054,11206591725446955581276249615730580⟩,⟨1557093003531044138942071695345454,1557534514837380349243927883058369⟩,⟨129315607238574863313243905882445,129353555949045487268072452731809⟩,⟨7786420822966097550861694609459,7792311784303690692067128140590⟩]
def chunk (j : Fin 10) : DyadicBox := obs[j.val]?.getD (integer 0)
theorem checked_T : shiftAffineDataW41 A B (highTimeBoxW44 p) = T := by decide +kernel
theorem checked_K : longHighCoeffW44 B W p = some K := by decide +kernel

theorem checked00 :
    longHighChunkW44 T K ObsCacheN10W40.table 0 = some (chunk 0) := by decide +kernel

theorem checked01 :
    longHighChunkW44 T K ObsCacheN10W40.table 1 = some (chunk 1) := by decide +kernel

theorem checked02 :
    longHighChunkW44 T K ObsCacheN10W40.table 2 = some (chunk 2) := by decide +kernel

theorem checked03 :
    longHighChunkW44 T K ObsCacheN10W40.table 3 = some (chunk 3) := by decide +kernel

theorem checked04 :
    longHighChunkW44 T K ObsCacheN10W40.table 4 = some (chunk 4) := by decide +kernel

theorem checked05 :
    longHighChunkW44 T K ObsCacheN10W40.table 5 = some (chunk 5) := by decide +kernel

theorem checked06 :
    longHighChunkW44 T K ObsCacheN10W40.table 6 = some (chunk 6) := by decide +kernel

theorem checked07 :
    longHighChunkW44 T K ObsCacheN10W40.table 7 = some (chunk 7) := by decide +kernel

theorem checked08 :
    longHighChunkW44 T K ObsCacheN10W40.table 8 = some (chunk 8) := by decide +kernel

theorem checked09 :
    longHighChunkW44 T K ObsCacheN10W40.table 9 = some (chunk 9) := by decide +kernel

theorem allChunks (j : Fin 10) :
    longHighChunkW44 T K ObsCacheN10W40.table j = some (chunk j) := by
  fin_cases j
  · exact checked00
  · exact checked01
  · exact checked02
  · exact checked03
  · exact checked04
  · exact checked05
  · exact checked06
  · exact checked07
  · exact checked08
  · exact checked09

theorem cert :
    ∃ K, longHighCoeffW44 B W p = some K ∧
      longHighRowW44 (shiftAffineDataW41 A B (highTimeBoxW44 p)) K ObsCacheN10W40.table p = some (row p) := by
  refine ⟨K,checked_K,?_⟩
  rw [checked_T,longHighRow_from_chunks_w44 _ _ _ _ _ allChunks]
  decide +kernel

#print axioms cert
end MathProofs.SequentialRobustLearning.LongHighStateW44.P430


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P431
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨21,by decide⟩,⟨5,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨297722107304784609690435629404415892506,297722107304784609690435629404415892507⟩,⟨1637471590176315353297395961724287408783,1637471590176315353297395961724287408789⟩,⟨658263579250878772025553176613163538330,658561301358183556635243612242567954226⟩,⟨595444214609569219380871258808831785012,595444214609569219380871258808831785014⟩⟩
def K : DyadicBox := ⟨2407395845040915239516227807992826680209,2411474766928041056405205391959496524784⟩
def obs : Array DyadicBox := #[⟨230377935047718162720978082955353,232967249994843912282527566751640⟩,⟨1389655411797379993389859740166718,1403623296083060569680120342269824⟩,⟨6348182146033846305098412114356015,6404454438926705333395147070733440⟩,⟨19040302770190635438036106243886041,19182376200275712759219334092036560⟩,⟨33418990400455632725606332938348371,33608522041902683136380065980179534⟩,⟨28260309555397416543964367478925124,28360835141382129764531639618571883⟩,⟨9812443683253944922916281865918127,9828700739395813945095566098404315⟩,⟨1472994343454480002941290894183143,1473702273291739433941593505274455⟩,⟨122208990628740269962373223175450,122227228505279724987871245765228⟩,⟨7135917966504419469086974843458,7140664596033825503573937956526⟩]
def chunk (j : Fin 10) : DyadicBox := obs[j.val]?.getD (integer 0)
theorem checked_T : shiftAffineDataW41 A B (highTimeBoxW44 p) = T := by decide +kernel
theorem checked_K : longHighCoeffW44 B W p = some K := by decide +kernel

theorem checked00 :
    longHighChunkW44 T K ObsCacheN10W40.table 0 = some (chunk 0) := by decide +kernel

theorem checked01 :
    longHighChunkW44 T K ObsCacheN10W40.table 1 = some (chunk 1) := by decide +kernel

theorem checked02 :
    longHighChunkW44 T K ObsCacheN10W40.table 2 = some (chunk 2) := by decide +kernel

theorem checked03 :
    longHighChunkW44 T K ObsCacheN10W40.table 3 = some (chunk 3) := by decide +kernel

theorem checked04 :
    longHighChunkW44 T K ObsCacheN10W40.table 4 = some (chunk 4) := by decide +kernel

theorem checked05 :
    longHighChunkW44 T K ObsCacheN10W40.table 5 = some (chunk 5) := by decide +kernel

theorem checked06 :
    longHighChunkW44 T K ObsCacheN10W40.table 6 = some (chunk 6) := by decide +kernel

theorem checked07 :
    longHighChunkW44 T K ObsCacheN10W40.table 7 = some (chunk 7) := by decide +kernel

theorem checked08 :
    longHighChunkW44 T K ObsCacheN10W40.table 8 = some (chunk 8) := by decide +kernel

theorem checked09 :
    longHighChunkW44 T K ObsCacheN10W40.table 9 = some (chunk 9) := by decide +kernel

theorem allChunks (j : Fin 10) :
    longHighChunkW44 T K ObsCacheN10W40.table j = some (chunk j) := by
  fin_cases j
  · exact checked00
  · exact checked01
  · exact checked02
  · exact checked03
  · exact checked04
  · exact checked05
  · exact checked06
  · exact checked07
  · exact checked08
  · exact checked09

theorem cert :
    ∃ K, longHighCoeffW44 B W p = some K ∧
      longHighRowW44 (shiftAffineDataW41 A B (highTimeBoxW44 p)) K ObsCacheN10W40.table p = some (row p) := by
  refine ⟨K,checked_K,?_⟩
  rw [checked_T,longHighRow_from_chunks_w44 _ _ _ _ _ allChunks]
  decide +kernel

#print axioms cert
end MathProofs.SequentialRobustLearning.LongHighStateW44.P431
