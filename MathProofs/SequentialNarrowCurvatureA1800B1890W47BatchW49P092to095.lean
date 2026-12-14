import MathProofs.SequentialNarrowCurvatureReplayW47
import MathProofs.SequentialNarrowObsCacheN5W40Certified



open Set
namespace MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P092
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1800 1000).hull (ratio 1890 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : NarrowCurvTimeW47 := (⟨4,by decide⟩,⟨6,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨154278032944069506882219497580006475788,154278032944069506882219497580006475789⟩,⟨277700459299325112387995095644011656418,291585482264291368007394850426212239242⟩,⟨341108730839337679716587309149394317967,341263008872281749223469528646974324446⟩,⟨70116807095205313514333844776672991149,70148519807595727496022824353686411775⟩⟩
def K : DyadicBox := ⟨1224546005408238857098925344977963867070,1225692052772571710502766468141224736574⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-17683358631649535655129508764946515,-17116960001437471701143549784050813⟩
def obs : Array DyadicBox := #[⟨-530387747464204652852038554403561498,-485892146474213542717708583357832852⟩,⟨-1797685362726771229063367822025391203,-1738861796144492896336156910533830483⟩,⟨-1201956368556421148965731858598220616,-1187283016402013834224672568828897557⟩,⟨-269342830221023907408949832243331859,-265487581152510057876149445012831917⟩,⟨-22828816378332271273480766458667418,-22251341932869020075513273610637850⟩]
def chunk (j : Fin 5) : DyadicBox := obs[j.val]?.getD (integer 0)
theorem aff : fixedAffineDataW43 A B (narrowCurvTimeBoxW47 p) = T := by decide +kernel
theorem coeff : narrowCurvCoeffW47 B W p = some K := by decide +kernel

theorem chunk00 :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) 0 =
      some (chunk 0) := by decide +kernel

theorem chunk01 :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) 1 =
      some (chunk 1) := by decide +kernel

theorem chunk02 :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) 2 =
      some (chunk 2) := by decide +kernel

theorem chunk03 :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) 3 =
      some (chunk 3) := by decide +kernel

theorem chunk04 :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) 4 =
      some (chunk 4) := by decide +kernel

theorem chunks (j : Fin 5) :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) j =
      some (chunk j) := by
  fin_cases j
  · exact chunk00
  · exact chunk01
  · exact chunk02
  · exact chunk03
  · exact chunk04

theorem cert :
    narrowCurvHybridRowW47 B W K (fixedAffineDataW43 A B (narrowCurvTimeBoxW47 p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) p = some R := by
  rw [aff,narrowCurvHybridRow_from_chunks_w47 _ _ _ _ _ _ _ _ chunks]
  decide +kernel
#print axioms cert
end MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P092



open Set
namespace MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P093
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1800 1000).hull (ratio 1890 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : NarrowCurvTimeW47 := (⟨4,by decide⟩,⟨6,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨186004333976868956581155109851761735667,186004333976868956581155109851761735668⟩,⟨334807801158364121846079197733171124200,351548191216282327938383157619829680413⟩,⟨411255582422857263000933947882245197559,411441586756834131957515102992096959298⟩,⟨122879389027312219499927745540373763559,122934965413122853701420250174268098147⟩⟩
def K : DyadicBox := ⟨1537966871260085728968076294219437292073,1539723690289062529295128349167050438036⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-34201269878277125726409033064887192,-32820300976977483742988465786596524⟩
def obs : Array DyadicBox := #[⟨-1009221766137704721585716940368142479,-910304761405578476605180472023275373⟩,⟨-3393643493624306074049636314600376657,-3256697539349708783766204419554899669⟩,⟨-2389049486837358147554508935443762207,-2336160788488154779400051109969501575⟩,⟨-555579665749787674848824263988117681,-547436395401269846412571360992473253⟩,⟨-45000132384547048457660647541957947,-43403071176363604344698485055383101⟩]
def chunk (j : Fin 5) : DyadicBox := obs[j.val]?.getD (integer 0)
theorem aff : fixedAffineDataW43 A B (narrowCurvTimeBoxW47 p) = T := by decide +kernel
theorem coeff : narrowCurvCoeffW47 B W p = some K := by decide +kernel

theorem chunk00 :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) 0 =
      some (chunk 0) := by decide +kernel

theorem chunk01 :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) 1 =
      some (chunk 1) := by decide +kernel

theorem chunk02 :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) 2 =
      some (chunk 2) := by decide +kernel

theorem chunk03 :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) 3 =
      some (chunk 3) := by decide +kernel

theorem chunk04 :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) 4 =
      some (chunk 4) := by decide +kernel

theorem chunks (j : Fin 5) :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) j =
      some (chunk j) := by
  fin_cases j
  · exact chunk00
  · exact chunk01
  · exact chunk02
  · exact chunk03
  · exact chunk04

theorem cert :
    narrowCurvHybridRowW47 B W K (fixedAffineDataW43 A B (narrowCurvTimeBoxW47 p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) p = some R := by
  rw [aff,narrowCurvHybridRow_from_chunks_w47 _ _ _ _ _ _ _ _ chunks]
  decide +kernel
#print axioms cert
end MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P093



open Set
namespace MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P094
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1800 1000).hull (ratio 1890 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : NarrowCurvTimeW47 := (⟨4,by decide⟩,⟨7,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨152895778436461998700690736419580494220,152895778436461998700690736419580494221⟩,⟨275212401185631597661243325555244889595,288973021244913177544305491833007134078⟩,⟨338052566123017479127227218223692472720,338205461901453941125927908960112053217⟩,⟨68249006819867363876707033669638543166,68279874756013843914643129116798035955⟩⟩
def K : DyadicBox := ⟨1213619755587795549370628699307215555604,1214745726414828016260255613363051908904⟩
def mask : ℕ := 1267650600228229392700610183167
def R : DyadicBox := ⟨-12883813968030095191525543865228614,-12440455528918856730721872303222085⟩
def obs : Array DyadicBox := #[⟨-513226365648687528579669306385211564,-470519117535070576555837514081272105⟩,⟨-1738743309895304541458444170660532744,-1682417178999536282666700081386502422⟩,⟨-1166132066623219930644538323704530774,-1142083409900334543120549883592854861⟩,⟨-260132632116066059917843277144577610,-256428259185021863186488120341961993⟩,⟨-22117817625633352848168034105437802,-21567524902423389127346471661450849⟩]
def chunk (j : Fin 5) : DyadicBox := obs[j.val]?.getD (integer 0)
theorem aff : fixedAffineDataW43 A B (narrowCurvTimeBoxW47 p) = T := by decide +kernel
theorem coeff : narrowCurvCoeffW47 B W p = some K := by decide +kernel

theorem chunk00 :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) 0 =
      some (chunk 0) := by decide +kernel

theorem chunk01 :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) 1 =
      some (chunk 1) := by decide +kernel

theorem chunk02 :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) 2 =
      some (chunk 2) := by decide +kernel

theorem chunk03 :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) 3 =
      some (chunk 3) := by decide +kernel

theorem chunk04 :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) 4 =
      some (chunk 4) := by decide +kernel

theorem chunks (j : Fin 5) :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) j =
      some (chunk j) := by
  fin_cases j
  · exact chunk00
  · exact chunk01
  · exact chunk02
  · exact chunk03
  · exact chunk04

theorem cert :
    narrowCurvHybridRowW47 B W K (fixedAffineDataW43 A B (narrowCurvTimeBoxW47 p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) p = some R := by
  rw [aff,narrowCurvHybridRow_from_chunks_w47 _ _ _ _ _ _ _ _ chunks]
  decide +kernel
#print axioms cert
end MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P094



open Set
namespace MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P095
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1800 1000).hull (ratio 1890 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : NarrowCurvTimeW47 := (⟨4,by decide⟩,⟨7,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨187386588484476464762683871012187717235,187386588484476464762683871012187717236⟩,⟨337295859272057636572830967821937891022,354160652235660518401472516213034785577⟩,⟨414311747139177463590294038807947042806,414499133727661940055056722678959230527⟩,⟨125639259028447294297071111122632719210,125696083659396388505256127455116949304⟩⟩
def K : DyadicBox := ⟨1554814364091348382923387676930304995467,1556605771925397966410543614740036386958⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-26385533941149196389301438430786331,-25284084927708799847778845916624204⟩
def obs : Array DyadicBox := #[⟨-1034113676674776911701123185793698214,-932242140496509714367052815340365230⟩,⟨-3471370343201029488021809455807159519,-3330251843951841763760798215398450441⟩,⟨-2454640269582412319653965806515939806,-2391288667659892180522167982852035244⟩,⟨-571768914061529306451123740690097137,-563427671370839165071779986139527715⟩,⟨-46279579484715509652473524366560975,-44615973828393282088584413663381164⟩]
def chunk (j : Fin 5) : DyadicBox := obs[j.val]?.getD (integer 0)
theorem aff : fixedAffineDataW43 A B (narrowCurvTimeBoxW47 p) = T := by decide +kernel
theorem coeff : narrowCurvCoeffW47 B W p = some K := by decide +kernel

theorem chunk00 :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) 0 =
      some (chunk 0) := by decide +kernel

theorem chunk01 :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) 1 =
      some (chunk 1) := by decide +kernel

theorem chunk02 :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) 2 =
      some (chunk 2) := by decide +kernel

theorem chunk03 :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) 3 =
      some (chunk 3) := by decide +kernel

theorem chunk04 :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) 4 =
      some (chunk 4) := by decide +kernel

theorem chunks (j : Fin 5) :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) j =
      some (chunk j) := by
  fin_cases j
  · exact chunk00
  · exact chunk01
  · exact chunk02
  · exact chunk03
  · exact chunk04

theorem cert :
    narrowCurvHybridRowW47 B W K (fixedAffineDataW43 A B (narrowCurvTimeBoxW47 p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) p = some R := by
  rw [aff,narrowCurvHybridRow_from_chunks_w47 _ _ _ _ _ _ _ _ chunks]
  decide +kernel
#print axioms cert
end MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P095
