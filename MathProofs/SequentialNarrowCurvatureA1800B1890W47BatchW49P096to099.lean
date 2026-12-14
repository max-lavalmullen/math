import MathProofs.SequentialNarrowCurvatureReplayW47
import MathProofs.SequentialNarrowObsCacheN5W40Certified



open Set
namespace MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P096
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1800 1000).hull (ratio 1890 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : NarrowCurvTimeW47 := (⟨4,by decide⟩,⟨8,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨151917702957165494511368337906107596933,151917702957165494511368337906107596934⟩,⟨273451865322897890120463008230993674479,287124458589042784626486158642543358206⟩,⟨335890041238292908364635395110403896818,336041958941250073859146763448310004419⟩,⟨66947599275431057300556182578083984724,66977878605722975463062087681013918689⟩⟩
def K : DyadicBox := ⟨1206006122677872616440831637122394527397,1207118156431798512251173610972706327488⟩
def mask : ℕ := 1267650600228229392700610183167
def R : DyadicBox := ⟨-8146941609048440494134912666178414,-7868393255524775195895683363847597⟩
def obs : Array DyadicBox := #[⟨-501265612662904561381780366548505089,-459795047813130200274153002769906901⟩,⟨-1697665044596391038848103045352939672,-1643059614584049696349308231609323063⟩,⟨-1137504006961518697900748623328569607,-1114221697865465205266500360214706388⟩,⟨-253757549325624745277306105505381542,-250157576507466652946384576079207145⟩,⟨-21625145690362205349368791629060454,-21093427457247930233293361872445137⟩]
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
end MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P096



open Set
namespace MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P097
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1800 1000).hull (ratio 1890 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : NarrowCurvTimeW47 := (⟨4,by decide⟩,⟨8,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨188364663963772968952006269525660614522,188364663963772968952006269525660614523⟩,⟨339056395134791344113611285146189106139,356009214891530911319291849403498561449⟩,⟨416474272023902034352885861921235618708,416662636687865807321837868190761279326⟩,⟨127616890395001996890632197645471601386,127674609477044060208990692533597097366⟩⟩
def K : DyadicBox := ⟨1566923290410188741236076801509312451447,1568739660852884914418160453668308725517⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-17386239978570691390351938866103448,-16656003275375943480872837641466030⟩
def obs : Array DyadicBox := #[⟨-1051962655875516881046219619634308982,-947971380661792285762215572175813292⟩,⟨-3526645818827384971958806649814329962,-3382550226536468829638198769665171668⟩,⟨-2498667102553265252807805903970301095,-2433206915432643176172756022600264046⟩,⟨-583434011131442581276608570076343908,-574954289096790670880333819017330211⟩,⟨-47204176050556345545745578627837042,-45492091243572817631510575071757939⟩]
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
end MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P097



open Set
namespace MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P098
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1800 1000).hull (ratio 1890 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : NarrowCurvTimeW47 := (⟨4,by decide⟩,⟨9,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨151366508438937004004139041625174639139,151366508438937004004139041625174639140⟩,⟨272459715190086607207450274925314350449,286082700949590937567822788671580067975⟩,⟨334671350158489715853151421033261127136,334822716666928652857155560074886301778⟩,⟨66221533295824077209939539971171105873,66251484238065517317225808419823829129⟩⟩
def K : DyadicBox := ⟨1201757904951778781280058398025696564030,1202862181085224270807739146433668241992⟩
def mask : ℕ := 1267650600228229392700610183167
def R : DyadicBox := ⟨-3486081690166452977481489241429105,-3367324318105127489505234130286209⟩
def obs : Array DyadicBox := #[⟨-494591901994453840373910607550844349,-453807818904050271684801112109400787⟩,⟨-1674747000651587141404709117484103697,-1621094418570214301634799934487572549⟩,⟨-1121569387046806543510135238134656665,-1098709721714488410711333302026358736⟩,⟨-250216052626622009301865337425599181,-246674050976337874624318676045693200⟩,⟨-21351244710223892077769789857603006,-20829759066393275884993738463114622⟩]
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
end MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P098



open Set
namespace MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P099
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1800 1000).hull (ratio 1890 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : NarrowCurvTimeW47 := (⟨4,by decide⟩,⟨9,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨188915858482001459459235565806593572316,188915858482001459459235565806593572317⟩,⟨340048545267602627026624018451868430168,357050972530982758377955219374461851680⟩,⟨417692963103705226864369835998378388390,417881878962187228323829071564184981966⟩,⟨128740473200255410420053911584635263468,128798700460861586544169720680783899956⟩⟩
def K : DyadicBox := ⟨1573816780832732583740907728729304057916,1575647400177781647382912489725835615092⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-7614583737159633998370779748268354,-7293665375471482805947293062983356⟩
def obs : Array DyadicBox := #[⟨-1062109050213333008509428519015900205,-956912570257939037480271905055785473⟩,⟨-3557892813199286060148802807168976197,-3412111080831607108576624197142801545⟩,⟨-2523630194802054355157138672692876705,-2456954444687766632024533072890075886⟩,⟨-590085061347322261271033773270533893,-581527989416001429909481131861487648⟩,⟨-47732393093939375447792198430401226,-45992469753131410649487928083700663⟩]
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
end MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P099
