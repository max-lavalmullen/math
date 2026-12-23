import MathProofs.SequentialLongHighStateW44Literals


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P028
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨1,by decide⟩,⟨4,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨16088184975928439183719634687855532862,16088184975928439183719634687855532863⟩,⟨88485017367606415510457990783205430741,88485017367606415510457990783205430747⟩,⟨35570976981777779035204112294848583157,35587065166753707474387831929536438693⟩,⟨32176369951856878367439269375711065724,32176369951856878367439269375711065726⟩⟩
def K : DyadicBox := ⟨372669277784789929952717419678042598125,372671120027399882072413732407722229861⟩
def obs : Array DyadicBox := #[⟨3539245605947970062724709091469758778,3539302036224089968369143014969896120⟩,⟨2500058062712430950908344011938597626,2500156719792364026986491800677400158⟩,⟨1247291636836257959369929933651075070,1247373154465379979652033590967769888⟩,⟨439377326465479103692898975663774020,439417150420964990206375439610361873⟩,⟨109238599860544477405798401058815394,109251171079428658543408012877831467⟩,⟨19158168582525295784555937014839173,19160821554741493189389464953254253⟩,⟨2368674740933752067513307850026533,2369055252636040387503938969042853⟩,⟨206318900667777232385238083261030,206356331003983467361642094183019⟩,⟨12651675944955108318582622762783,12654214852244772504407583891515⟩,⟨545782931799534731283690083513,545902085840068047009068940839⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P028


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P029
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨1,by decide⟩,⟨4,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨24745699054584176431885318203956652512,24745699054584176431885318203956652513⟩,⟨136101344800212970375369250121761588816,136101344800212970375369250121761588822⟩,⟨54712740609685614090898438548948158704,54737486308740198267330323867152115359⟩,⟨49491398109168352863770636407913305024,49491398109168352863770636407913305026⟩⟩
def K : DyadicBox := ⟨375460712986144330369324195282064315002,375465104098490670702290736780153351396⟩
def obs : Array DyadicBox := #[⟨5253772234218333954078056815184115206,5253932354547806025201768419985660646⟩,⟨3720986807573918657800057034045160965,3721211641648026807557497921631670971⟩,⟨1866072917952757190328145110306814752,1866258022016040803465843713539749497⟩,⟨662331935663426430195943683046120363,662421875784557685529388096878403291⟩,⟨166264960441022048244066132314171808,166293147151455685251490088677037637⟩,⟨29493884098142814167301855385279167,29499778918432351349406532764209286⟩,⟨3693545999943799868401039218214657,3694382354482702868814157139771063⟩,⟨326193337272256359107746940490491,326274572935057196764615001646593⟩,⟨20293219119236808430720766453592,20298650260607545443938520912488⟩,⟨888375706949386228113243983149,888626492344435009031226387594⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P029


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P030
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨1,by decide⟩,⟨5,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨15337670262478776695869009432810862033,15337670262478776695869009432810862034⟩,⟨84357186443633271827279551880459741181,84357186443633271827279551880459741187⟩,⟨33911588950340575274566379855944815954,33926926620603054051262248865377626820⟩,⟨30675340524957553391738018865621724066,30675340524957553391738018865621724068⟩⟩
def K : DyadicBox := ⟨372483783556353022617999509440718041918,372485457092878867377372593534569914803⟩
def obs : Array DyadicBox := #[⟨3382112801991348925176556855093146711,3382163390687970406040882995563400028⟩,⟨2388664115340101602712040361042124634,2388753998768581513949696546027071738⟩,⟨1191323109461339741300935246695208250,1191397397327854818044875814481808186⟩,⟨419457092477462066076244375564749773,419493398881343041762268486854006033⟩,⟨104219836279659012852195051111280691,104231303185888553038003335943126324⟩,⟨18263923545266143668106306661394201,18266345071209444096457911933083785⟩,⟨2256104978800447972099012367358261,2256452570530790499298425329533611⟩,⟨196318828958541932137468465422646,196353052694626445812128120841999⟩,⟨12025503463167518796147866438817,12027827322383351556813262290165⟩,⟨518177929081936857558828489944,518287120282508689142920673996⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P030


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P031
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨1,by decide⟩,⟨5,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨25496213768033838919735943459001323341,25496213768033838919735943459001323342⟩,⟨140229175724186114058547689024507278375,140229175724186114058547689024507278381⟩,⟨56372128641122817851536170987851925906,56397624854890851690455906931310927233⟩,⟨50992427536067677839471886918002646682,50992427536067677839471886918002646684⟩⟩
def K : DyadicBox := ⟨375759685545681967418341752463755079218,375764350767712046938613698711152193214⟩
def obs : Array DyadicBox := #[⟨5392544956884669781114633160916718386,5392717753507954091619989061179884318⟩,⟨3820408979652613339729914436763510502,3820646673647370524043888526126206607⟩,⟨1917042226333912389977967273041812588,1917237850318189811586932438773134490⟩,⟨680987796689731694291625895019967851,681082799034342222088740144094670844⟩,⟨171126012199006326595280066042578783,171155764749857171239925957371400626⟩,⟨30392647735598211244583862220461394,30398864625803907856026120142690206⟩,⟨3811078213315051996622026105973570,3811959342175689282291961732503977⟩,⟨337031668217635311044649777444043,337117148428652977458017638178749⟩,⟨20996156996439303229142281072018,21001863938780281059519383058634⟩,⟨920368571189548332397328464062,920631678187404059664935655744⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P031
