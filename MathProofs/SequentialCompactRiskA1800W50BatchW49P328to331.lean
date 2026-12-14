import MathProofs.SequentialCompactRiskA1800W50Scalar


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P328
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨16,by decide⟩,⟨4,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨323908242836016937149624116392524205494,323908242836016937149624116392524205495⟩,⟨583034837104830486869323409506543569888,583034837104830486869323409506543569892⟩,⟨716161124910433448037818921343871018347,716485033153269464974968545460263542556⟩,⟨647816485672033874299248232785048410988,647816485672033874299248232785048410990⟩⟩
def K : DyadicBox := ⟨3392882359736101047593659899277310547024,3401323004462551264562459558933339567452⟩
def obs : Array DyadicBox := #[⟨10257856669765476085066282340241834697,10302162842693905854600217971720131793⟩,⟨11105448478788720406895824245188749314,11127254422332989168050690957767454448⟩,⟨2683628193168616127599664095464697162,2686235548316731148804514562865071539⟩,⟨675192756939365983282539655455761839,675793908927875139775211107513350388⟩,⟨627979473969315592218676624822052944,628983432248727512927883598197736970⟩,⟨81177231295344271685066898029577265,81456701952000431036997039583246493⟩,⟨3251818874636341091692189288293553,3271722947788192973705462103671698⟩]
def chunk (j : Fin 7) : DyadicBox := obs[j.val]?.getD (integer 0)
theorem checked_T : shiftAffineDataW41 A B (compactRiskTimeBoxW50 p) = T := by decide +kernel
theorem checked_K : compactRiskCoeffW50 B W p = some K := by decide +kernel
theorem checked00 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 0 = some (chunk 0) := by decide +kernel
theorem checked01 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 1 = some (chunk 1) := by decide +kernel
theorem checked02 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 2 = some (chunk 2) := by decide +kernel
theorem checked03 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 3 = some (chunk 3) := by decide +kernel
theorem checked04 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 4 = some (chunk 4) := by decide +kernel
theorem checked05 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 5 = some (chunk 5) := by decide +kernel
theorem checked06 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 6 = some (chunk 6) := by decide +kernel
theorem chunks (j : Fin 7) :
    compactRiskChunkW50 T K NarrowObsCacheN7W40.table j = some (chunk j) := by
  fin_cases j
  · exact checked00
  · exact checked01
  · exact checked02
  · exact checked03
  · exact checked04
  · exact checked05
  · exact checked06

theorem checkedRow :
    compactRiskRowW50 (shiftAffineDataW41 A B (compactRiskTimeBoxW50 p)) K
      NarrowObsCacheN7W40.table p = some (row p) := by
  rw [checked_T, compactRiskRow_from_chunks_w50 _ _ _ _ _ chunks]
  decide +kernel

theorem checked : ∃ K, compactRiskCoeffW50 B W p = some K ∧
      compactRiskRowW50 (shiftAffineDataW41 A B (compactRiskTimeBoxW50 p)) K
        NarrowObsCacheN7W40.table p = some (row p) := ⟨K,checked_K,checkedRow⟩
#print axioms checked
end MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P328


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P329
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨16,by decide⟩,⟨4,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨336639881186981256632220709798555263802,336639881186981256632220709798555263803⟩,⟨605951786136566261937997277637399474842,605951786136566261937997277637399474846⟩,⟨744310777304415558413839989364605688266,744647417185602539670472210074404243533⟩,⟨673279762373962513264441419597110527604,673279762373962513264441419597110527606⟩⟩
def K : DyadicBox := ⟨4051973024129575519615477946161242350244,4062705817156459812983096359748052167378⟩
def obs : Array DyadicBox := #[⟨9770493151636714042549343523465756544,9816377244788682084077359252164205330⟩,⟨12159748146858510540626087657739651405,12184753244191540939963726321768890316⟩,⟨3809406876494809474398650970760117662,3812963051891200774205131711784399736⟩,⟨551649484246136115274672654893790221,552073637034847027971279446819707357⟩,⟨692766053531328036445777648436003848,693725466782530789224864716835299438⟩,⟨100915939027215368857846621965067248,101235976249867700121716187017842506⟩,⟨4290443004711835398965743380241440,4316288256484866327144539485838302⟩]
def chunk (j : Fin 7) : DyadicBox := obs[j.val]?.getD (integer 0)
theorem checked_T : shiftAffineDataW41 A B (compactRiskTimeBoxW50 p) = T := by decide +kernel
theorem checked_K : compactRiskCoeffW50 B W p = some K := by decide +kernel
theorem checked00 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 0 = some (chunk 0) := by decide +kernel
theorem checked01 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 1 = some (chunk 1) := by decide +kernel
theorem checked02 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 2 = some (chunk 2) := by decide +kernel
theorem checked03 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 3 = some (chunk 3) := by decide +kernel
theorem checked04 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 4 = some (chunk 4) := by decide +kernel
theorem checked05 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 5 = some (chunk 5) := by decide +kernel
theorem checked06 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 6 = some (chunk 6) := by decide +kernel
theorem chunks (j : Fin 7) :
    compactRiskChunkW50 T K NarrowObsCacheN7W40.table j = some (chunk j) := by
  fin_cases j
  · exact checked00
  · exact checked01
  · exact checked02
  · exact checked03
  · exact checked04
  · exact checked05
  · exact checked06

theorem checkedRow :
    compactRiskRowW50 (shiftAffineDataW41 A B (compactRiskTimeBoxW50 p)) K
      NarrowObsCacheN7W40.table p = some (row p) := by
  rw [checked_T, compactRiskRow_from_chunks_w50 _ _ _ _ _ chunks]
  decide +kernel

theorem checked : ∃ K, compactRiskCoeffW50 B W p = some K ∧
      compactRiskRowW50 (shiftAffineDataW41 A B (compactRiskTimeBoxW50 p)) K
        NarrowObsCacheN7W40.table p = some (row p) := ⟨K,checked_K,checkedRow⟩
#print axioms checked
end MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P329


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P330
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨16,by decide⟩,⟨5,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨322804544728002727608667314546870277804,322804544728002727608667314546870277805⟩,⟨581048180510404909695601166184366500046,581048180510404909695601166184366500050⟩,⟨713720848393614030742763432463130184224,714043652938342033470372099777677054505⟩,⟨645609089456005455217334629093740555608,645609089456005455217334629093740555610⟩⟩
def K : DyadicBox := ⟨3342144578511119264439340961348221330615,3350413326076958104069392993146082141398⟩
def obs : Array DyadicBox := #[⟨10294961708441930034610204742287682207,10339109528162506535497566114777796889⟩,⟨11006194808753230450147934670562260196,11027735036432064448506695263347380530⟩,⟨2596019994391996751237164926976730229,2598554020398150946441790917579034328⟩,⟨685822791201151431974664312131023438,686440745325308132636036613751392513⟩,⟨621918368167301463954934253157451737,622924235922021472692257788801709264⟩,⟨79625750597892194182131098572759449,79901595392000944937973233080574675⟩,⟨3176279217242837655695293797701283,3195737330231723787962164026531509⟩]
def chunk (j : Fin 7) : DyadicBox := obs[j.val]?.getD (integer 0)
theorem checked_T : shiftAffineDataW41 A B (compactRiskTimeBoxW50 p) = T := by decide +kernel
theorem checked_K : compactRiskCoeffW50 B W p = some K := by decide +kernel
theorem checked00 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 0 = some (chunk 0) := by decide +kernel
theorem checked01 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 1 = some (chunk 1) := by decide +kernel
theorem checked02 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 2 = some (chunk 2) := by decide +kernel
theorem checked03 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 3 = some (chunk 3) := by decide +kernel
theorem checked04 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 4 = some (chunk 4) := by decide +kernel
theorem checked05 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 5 = some (chunk 5) := by decide +kernel
theorem checked06 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 6 = some (chunk 6) := by decide +kernel
theorem chunks (j : Fin 7) :
    compactRiskChunkW50 T K NarrowObsCacheN7W40.table j = some (chunk j) := by
  fin_cases j
  · exact checked00
  · exact checked01
  · exact checked02
  · exact checked03
  · exact checked04
  · exact checked05
  · exact checked06

theorem checkedRow :
    compactRiskRowW50 (shiftAffineDataW41 A B (compactRiskTimeBoxW50 p)) K
      NarrowObsCacheN7W40.table p = some (row p) := by
  rw [checked_T, compactRiskRow_from_chunks_w50 _ _ _ _ _ chunks]
  decide +kernel

theorem checked : ∃ K, compactRiskCoeffW50 B W p = some K ∧
      compactRiskRowW50 (shiftAffineDataW41 A B (compactRiskTimeBoxW50 p)) K
        NarrowObsCacheN7W40.table p = some (row p) := ⟨K,checked_K,checkedRow⟩
#print axioms checked
end MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P330


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P331
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨16,by decide⟩,⟨5,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨337743579294995466173177511644209191492,337743579294995466173177511644209191493⟩,⟨607938442730991839111719520959576544684,607938442730991839111719520959576544688⟩,⟨746751053821234975708895478245346522388,747088797400529971175068655756990731583⟩,⟨675487158589990932346355023288418382984,675487158589990932346355023288418382986⟩⟩
def K : DyadicBox := ⟨4116139559951572192105354764937134464065,4127100984949509109299030211428014518001⟩
def obs : Array DyadicBox := #[⟨9723644000207226588916729672119307764,9769642880314917410886458901114808965⟩,⟨12242764423550667711855128490744872493,12268058212848812466670292751678829098⟩,⟨3916077693814788315342418794019898973,3919724602341285387639633604328910660⟩,⟨541488945341114039416044062625147987,541899638870483918135031926928275783⟩,⟨697813778353357335711955540898094858,698767426706147091127533351481874373⟩,⟨102785709692607709042132681386229833,103109069609037298364268859843845708⟩,⟨4396723351267689087526629663688353,4423156910845698577986600203834612⟩]
def chunk (j : Fin 7) : DyadicBox := obs[j.val]?.getD (integer 0)
theorem checked_T : shiftAffineDataW41 A B (compactRiskTimeBoxW50 p) = T := by decide +kernel
theorem checked_K : compactRiskCoeffW50 B W p = some K := by decide +kernel
theorem checked00 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 0 = some (chunk 0) := by decide +kernel
theorem checked01 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 1 = some (chunk 1) := by decide +kernel
theorem checked02 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 2 = some (chunk 2) := by decide +kernel
theorem checked03 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 3 = some (chunk 3) := by decide +kernel
theorem checked04 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 4 = some (chunk 4) := by decide +kernel
theorem checked05 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 5 = some (chunk 5) := by decide +kernel
theorem checked06 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 6 = some (chunk 6) := by decide +kernel
theorem chunks (j : Fin 7) :
    compactRiskChunkW50 T K NarrowObsCacheN7W40.table j = some (chunk j) := by
  fin_cases j
  · exact checked00
  · exact checked01
  · exact checked02
  · exact checked03
  · exact checked04
  · exact checked05
  · exact checked06

theorem checkedRow :
    compactRiskRowW50 (shiftAffineDataW41 A B (compactRiskTimeBoxW50 p)) K
      NarrowObsCacheN7W40.table p = some (row p) := by
  rw [checked_T, compactRiskRow_from_chunks_w50 _ _ _ _ _ chunks]
  decide +kernel

theorem checked : ∃ K, compactRiskCoeffW50 B W p = some K ∧
      compactRiskRowW50 (shiftAffineDataW41 A B (compactRiskTimeBoxW50 p)) K
        NarrowObsCacheN7W40.table p = some (row p) := ⟨K,checked_K,checkedRow⟩
#print axioms checked
end MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P331
