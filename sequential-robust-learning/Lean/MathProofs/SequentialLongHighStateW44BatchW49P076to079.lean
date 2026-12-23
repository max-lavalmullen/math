import MathProofs.SequentialLongHighStateW44Literals


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P076
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨3,by decide⟩,⟨8,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨41079078387742039485557617348928006437,41079078387742039485557617348928006438⟩,⟨225934931132581217170566895419104035403,225934931132581217170566895419104035409⟩,⟨90825842315297649302567891958479822232,90866921393685391342053449575828750241⟩,⟨82158156775484078971115234697856012874,82158156775484078971115234697856012876⟩⟩
def K : DyadicBox := ⟨384079299963256599571087485671091960076,384091678728794132420097132980118960896⟩
def obs : Array DyadicBox := #[⟨7814838008251959713565413473449917738,7815479786163648937472523260502083215⟩,⟨5588391311788384913178299790662018278,5588939229909325038879976269433729310⟩,⟨2854272043473673797453272049840044276,2854717522459316332872940149508037572⟩,⟨1038979300663241596011825229994211751,1039193599826403645300844029519515659⟩,⟨268775703540090880205047291958763005,268841949389253594373262191482320872⟩,⟨49259841670594598384223000486357755,49273453333298499534240019841417197⟩,⟨6376516850648181583040558449088865,6378406251401012759445093628540760⟩,⟨581360703017424546957677698187858,581539451406049515710596602679469⟩,⟨37242040461442480810493857127939,37253626789764175302488896465601⟩,⟨1672971134271329669604735487887,1673487407047593696816711445823⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P076


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P077
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨3,by decide⟩,⟨8,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨54199984350120730284187272731967092769,54199984350120730284187272731967092770⟩,⟨298099913925664016563030000025819010229,298099913925664016563030000025819010235⟩,⟨119836165398116934658338060010379242112,119890365382467055388622247283111209208⟩,⟨108399968700241460568374545463934185538,108399968700241460568374545463934185540⟩⟩
def K : DyadicBox := ⟨394349852118726698191836080657253958665,394371977982886085138924385712016332743⟩
def obs : Array DyadicBox := #[⟨9049369542523736104198545057333145248,9050745093770603674888131580882646900⟩,⟨6562377612559672770984902313554074648,6563267827778851327023113054049673605⟩,⟨3437555951337358782406165212573890975,3438205160936564639790300075209044571⟩,⟨1292329616194478175974087927600290262,1292642557741340468896572167153031646⟩,⟨346106693927469472170361395621458570,346203451450204301210788888941554335⟩,⟨65577232141593639413401036458462450,65597048826391014025994493278660390⟩,⟨8740779656861523200914704665257936,8743508235165549291663097401814382⟩,⟨816188747847273786773488466679748,816443307947415999398646175214701⟩,⟨53241052340527953331383236029949,53257218841490131213020743608888⟩,⟨2421906125917143074283195625669,2422607261441456769702716449281⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P077


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P078
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨3,by decide⟩,⟨9,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨40880648361179782902955070687792141631,40880648361179782902955070687792141632⟩,⟨224843565986488805966252888782856778970,224843565986488805966252888782856778976⟩,⟨90387113526568499998433661290708425146,90427994174929679781336616361396217291⟩,⟨81761296722359565805910141375584283262,81761296722359565805910141375584283264⟩⟩
def K : DyadicBox := ⟨383947467353860203044859635144651060528,383959722608581912531849809085077220868⟩
def obs : Array DyadicBox := #[⟨7790152963466549821662917116686168532,7790786024745615246672132318662941318⟩,⟨5569832436339191036085455032152012649,5570375914870875564670321691147700023⟩,⟨2843933232128967374069577182077103888,2844375375239870277716020068681340080⟩,⟨1034798992911240853478619657309568859,1035011703158035219010406471841194224⟩,⟨267572010061043797686727356665046591,267637772145129861612250908672957532⟩,⟨49016355638860918465735289193790889,49029870070270790885071937945581122⟩,⟨6342204997333010807229443839771913,6344081309721810627492831925286140⟩,⟨578007585928011804181535395610145,578185146229299230200170639754952⟩,⟨37015280076254270184287531411861,37026793458993724320790832580138⟩,⟨1662366216874887066995586192703,1662879458256443937721186451593⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P078


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P079
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨3,by decide⟩,⟨9,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨54398414376682986866789819393102957575,54398414376682986866789819393102957576⟩,⟨299191279071756427767344006662066266662,299191279071756427767344006662066266668⟩,⟨120274894186846083962472290678150639198,120329292601222766949339080497543742159⟩,⟨108796828753365973733579638786205915150,108796828753365973733579638786205915152⟩⟩
def K : DyadicBox := ⟨394529275845991663606217589247708825604,394551574160862575023787144850589425556⟩
def obs : Array DyadicBox := #[⟨9061868858813225177654625956173487700,9063257830138713835698718619437824793⟩,⟨6573189003505802533886389204701807237,6574085309868573300304879301432833446⟩,⟨3444831566047879843214009189621333369,3445483408566336545996839261066179094⟩,⟨1295807919057294150804785162112481643,1296122185290775658874662081203785412⟩,⟨347241433901930460563146177765693941,347338616326412088630994859959827546⟩,⟨65827025463346305166430809958959667,65846931035693365685158605102976149⟩,⟨8777885699956294780807223243908691,8780626497981117803957651577252802⟩,⟨819921720144874427549926068435975,820177386656431257038101782363452⟩,⟨53496511855653928563748962077896,53512744310038540624002777477619⟩,⟨2433849122145571489734896327858,2434552838555877312325837112533⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P079
