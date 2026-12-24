import MathProofs.OrderValueStrongAverage.StabilityInv00
import MathProofs.OrderValueStrongAverage.StabilityInv01
import MathProofs.OrderValueStrongAverage.StabilityInv02
import MathProofs.OrderValueStrongAverage.StabilityInv03
import MathProofs.OrderValueStrongAverage.StabilityInv04
import MathProofs.OrderValueStrongAverage.StabilityInv05
import MathProofs.OrderValueStrongAverage.StabilityInv06
import MathProofs.OrderValueStrongAverage.StabilityInv07
import MathProofs.OrderValueStrongAverage.StabilityInv08
import MathProofs.OrderValueStrongAverage.StabilityInv09
import MathProofs.OrderValueStrongAverage.StabilityInv10
import MathProofs.OrderValueStrongAverage.StabilityInv11
import MathProofs.OrderValueStrongAverage.StabilityInv12
import MathProofs.OrderValueStrongAverage.StabilityInv13
import MathProofs.OrderValueStrongAverage.StabilityInv14
import MathProofs.OrderValueStrongAverage.StabilityInv15
import MathProofs.OrderValueStrongAverage.StabilityInv16
import MathProofs.OrderValueStrongAverage.StabilityInv17
import MathProofs.OrderValueStrongAverage.StabilityInv18
import MathProofs.OrderValueStrongAverage.StabilityInv19
import MathProofs.OrderValueStrongAverage.StabilityInv20
import MathProofs.OrderValueStrongAverage.StabilityInv21
import MathProofs.OrderValueStrongAverage.StabilityInv22
import MathProofs.OrderValueStrongAverage.StabilityInv23
import MathProofs.OrderValueStrongAverage.StabilityInv24
import MathProofs.OrderValueStrongAverage.StabilityInv25
import MathProofs.OrderValueStrongAverage.StabilityInv26
import MathProofs.OrderValueStrongAverage.StabilityInv27
import MathProofs.OrderValueStrongAverage.StabilityInv28
import MathProofs.OrderValueStrongAverage.StabilityInv29
import MathProofs.OrderValueStrongAverage.StabilityInv30
import MathProofs.OrderValueStrongAverage.StabilityInv31
import MathProofs.OrderValueStrongAverage.StabilityInv32
import MathProofs.OrderValueStrongAverage.StabilityInv33
import MathProofs.OrderValueStrongAverage.StabilityInv34
import MathProofs.OrderValueStrongAverage.StabilityInv35
import MathProofs.OrderValueStrongAverage.StabilityInv36
import MathProofs.OrderValueStrongAverage.StabilityInv37
import MathProofs.OrderValueStrongAverage.StabilityInv38
import MathProofs.OrderValueStrongAverage.StabilityInv39
import MathProofs.OrderValueStrongAverage.StabilityInv40
import MathProofs.OrderValueStrongAverage.StabilityInv41
import MathProofs.OrderValueStrongAverage.StabilityInv42
import MathProofs.OrderValueStrongAverage.StabilityInv43
import MathProofs.OrderValueStrongAverage.StabilityInv44
import MathProofs.OrderValueStrongAverage.StabilityInv45
import MathProofs.OrderValueStrongAverage.StabilityInv46
import MathProofs.OrderValueStrongAverage.StabilityInv47
import MathProofs.OrderValueStrongAverage.StabilityInv48
import MathProofs.OrderValueStrongAverage.StabilityInv49
import MathProofs.OrderValueStrongAverage.StabilityInv50
import MathProofs.OrderValueStrongAverage.StabilityInv51
import MathProofs.OrderValueStrongAverage.StabilityInv52
import MathProofs.OrderValueStrongAverage.StabilityInv53
import MathProofs.OrderValueStrongAverage.StabilityInv54
import MathProofs.OrderValueStrongAverage.StabilityInv55
import MathProofs.OrderValueStrongAverage.StabilityInv56
import MathProofs.OrderValueStrongAverage.StabilityInv57
import MathProofs.OrderValueStrongAverage.StabilityInv58
import MathProofs.OrderValueStrongAverage.StabilityInv59
import MathProofs.OrderValueStrongAverage.StabilityInv60
import MathProofs.OrderValueStrongAverage.StabilityInv61
import MathProofs.OrderValueStrongAverage.StabilityInv62
import MathProofs.OrderValueStrongAverage.StabilityInv63
import MathProofs.OrderValueStrongAverage.StabilityInv64
import MathProofs.OrderValueStrongAverage.StabilityInv65
import MathProofs.OrderValueStrongAverage.StabilityInv66
import MathProofs.OrderValueStrongAverage.StabilityInv67
import MathProofs.OrderValueStrongAverage.StabilityInv68
import MathProofs.OrderValueStrongAverage.StabilityInv69
import MathProofs.OrderValueStrongAverage.StabilityInv70
import MathProofs.OrderValueStrongAverage.StabilityInv71
import MathProofs.OrderValueStrongAverage.StabilityInv72
import MathProofs.OrderValueStrongAverage.StabilityInv73
import MathProofs.OrderValueStrongAverage.StabilityInv74
import MathProofs.OrderValueStrongAverage.StabilityInv75
import MathProofs.OrderValueStrongAverage.StabilityInv76
import MathProofs.OrderValueStrongAverage.StabilityInv77
import MathProofs.OrderValueStrongAverage.StabilityInv78
import MathProofs.OrderValueStrongAverage.StabilityInv79
import MathProofs.OrderValueStrongAverage.StabilityInv80
import MathProofs.OrderValueStrongAverage.StabilityInv81
import MathProofs.OrderValueStrongAverage.StabilityInv82
import MathProofs.OrderValueStrongAverage.StabilityInv83
import MathProofs.OrderValueStrongAverage.StabilityInv84
import MathProofs.OrderValueStrongAverage.StabilityInv85
import MathProofs.OrderValueStrongAverage.StabilityInv86
import MathProofs.OrderValueStrongAverage.StabilityInv87
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset MeasureTheory
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def profile42 (k:Fin 88):ℚ :=
  if k=0 then 1186328/1537897 else
  if k=1 then 1814384/1537897 else
  if k=2 then 628056/1537897 else
  if k.val<14 then 548262/1537897 else
  if k.val<45 then 558272/1537897 else
  if k.val<56 then 79794/1537897 else
  if k.val<87 then 69784/1537897 else
  338913915439/45745262998392

theorem profile42_stable (v:Coord 42→ℝ)
    (hrow:∀ j:Fin 87,dot (realRow ⟨j.val,by omega⟩) v≤0)
    (R η:ℝ)(r:dot rCoeff42 v=R)
    (gap:∑ j:Fin 87,(reducedWeight j:ℝ)*dot (realRow ⟨j.val,by omega⟩) v= -η)
    (k:Fin 88):
    |dot (fun z=>liftScale z*(if k=reducedIndex z then 1 else 0)) v-(profile42 k:ℝ)*R|≤217086*η:=by
  fin_cases k
  · have K:=inverse_stability inv0 invDen0 (0:Fin 88) v invCheck0 invWeight0 hrow R η r gap
    rw [invStar0] at K
    convert K using 1
  · have K:=inverse_stability inv1 invDen1 (1:Fin 88) v invCheck1 invWeight1 hrow R η r gap
    rw [invStar1] at K
    convert K using 1
  · have K:=inverse_stability inv2 invDen2 (2:Fin 88) v invCheck2 invWeight2 hrow R η r gap
    rw [invStar2] at K
    convert K using 1
  · have K:=inverse_stability inv3 invDen3 (3:Fin 88) v invCheck3 invWeight3 hrow R η r gap
    rw [invStar3] at K
    convert K using 1
  · have K:=inverse_stability inv4 invDen4 (4:Fin 88) v invCheck4 invWeight4 hrow R η r gap
    rw [invStar4] at K
    convert K using 1
  · have K:=inverse_stability inv5 invDen5 (5:Fin 88) v invCheck5 invWeight5 hrow R η r gap
    rw [invStar5] at K
    convert K using 1
  · have K:=inverse_stability inv6 invDen6 (6:Fin 88) v invCheck6 invWeight6 hrow R η r gap
    rw [invStar6] at K
    convert K using 1
  · have K:=inverse_stability inv7 invDen7 (7:Fin 88) v invCheck7 invWeight7 hrow R η r gap
    rw [invStar7] at K
    convert K using 1
  · have K:=inverse_stability inv8 invDen8 (8:Fin 88) v invCheck8 invWeight8 hrow R η r gap
    rw [invStar8] at K
    convert K using 1
  · have K:=inverse_stability inv9 invDen9 (9:Fin 88) v invCheck9 invWeight9 hrow R η r gap
    rw [invStar9] at K
    convert K using 1
  · have K:=inverse_stability inv10 invDen10 (10:Fin 88) v invCheck10 invWeight10 hrow R η r gap
    rw [invStar10] at K
    convert K using 1
  · have K:=inverse_stability inv11 invDen11 (11:Fin 88) v invCheck11 invWeight11 hrow R η r gap
    rw [invStar11] at K
    convert K using 1
  · have K:=inverse_stability inv12 invDen12 (12:Fin 88) v invCheck12 invWeight12 hrow R η r gap
    rw [invStar12] at K
    convert K using 1
  · have K:=inverse_stability inv13 invDen13 (13:Fin 88) v invCheck13 invWeight13 hrow R η r gap
    rw [invStar13] at K
    convert K using 1
  · have K:=inverse_stability inv14 invDen14 (14:Fin 88) v invCheck14 invWeight14 hrow R η r gap
    rw [invStar14] at K
    convert K using 1
  · have K:=inverse_stability inv15 invDen15 (15:Fin 88) v invCheck15 invWeight15 hrow R η r gap
    rw [invStar15] at K
    convert K using 1
  · have K:=inverse_stability inv16 invDen16 (16:Fin 88) v invCheck16 invWeight16 hrow R η r gap
    rw [invStar16] at K
    convert K using 1
  · have K:=inverse_stability inv17 invDen17 (17:Fin 88) v invCheck17 invWeight17 hrow R η r gap
    rw [invStar17] at K
    convert K using 1
  · have K:=inverse_stability inv18 invDen18 (18:Fin 88) v invCheck18 invWeight18 hrow R η r gap
    rw [invStar18] at K
    convert K using 1
  · have K:=inverse_stability inv19 invDen19 (19:Fin 88) v invCheck19 invWeight19 hrow R η r gap
    rw [invStar19] at K
    convert K using 1
  · have K:=inverse_stability inv20 invDen20 (20:Fin 88) v invCheck20 invWeight20 hrow R η r gap
    rw [invStar20] at K
    convert K using 1
  · have K:=inverse_stability inv21 invDen21 (21:Fin 88) v invCheck21 invWeight21 hrow R η r gap
    rw [invStar21] at K
    convert K using 1
  · have K:=inverse_stability inv22 invDen22 (22:Fin 88) v invCheck22 invWeight22 hrow R η r gap
    rw [invStar22] at K
    convert K using 1
  · have K:=inverse_stability inv23 invDen23 (23:Fin 88) v invCheck23 invWeight23 hrow R η r gap
    rw [invStar23] at K
    convert K using 1
  · have K:=inverse_stability inv24 invDen24 (24:Fin 88) v invCheck24 invWeight24 hrow R η r gap
    rw [invStar24] at K
    convert K using 1
  · have K:=inverse_stability inv25 invDen25 (25:Fin 88) v invCheck25 invWeight25 hrow R η r gap
    rw [invStar25] at K
    convert K using 1
  · have K:=inverse_stability inv26 invDen26 (26:Fin 88) v invCheck26 invWeight26 hrow R η r gap
    rw [invStar26] at K
    convert K using 1
  · have K:=inverse_stability inv27 invDen27 (27:Fin 88) v invCheck27 invWeight27 hrow R η r gap
    rw [invStar27] at K
    convert K using 1
  · have K:=inverse_stability inv28 invDen28 (28:Fin 88) v invCheck28 invWeight28 hrow R η r gap
    rw [invStar28] at K
    convert K using 1
  · have K:=inverse_stability inv29 invDen29 (29:Fin 88) v invCheck29 invWeight29 hrow R η r gap
    rw [invStar29] at K
    convert K using 1
  · have K:=inverse_stability inv30 invDen30 (30:Fin 88) v invCheck30 invWeight30 hrow R η r gap
    rw [invStar30] at K
    convert K using 1
  · have K:=inverse_stability inv31 invDen31 (31:Fin 88) v invCheck31 invWeight31 hrow R η r gap
    rw [invStar31] at K
    convert K using 1
  · have K:=inverse_stability inv32 invDen32 (32:Fin 88) v invCheck32 invWeight32 hrow R η r gap
    rw [invStar32] at K
    convert K using 1
  · have K:=inverse_stability inv33 invDen33 (33:Fin 88) v invCheck33 invWeight33 hrow R η r gap
    rw [invStar33] at K
    convert K using 1
  · have K:=inverse_stability inv34 invDen34 (34:Fin 88) v invCheck34 invWeight34 hrow R η r gap
    rw [invStar34] at K
    convert K using 1
  · have K:=inverse_stability inv35 invDen35 (35:Fin 88) v invCheck35 invWeight35 hrow R η r gap
    rw [invStar35] at K
    convert K using 1
  · have K:=inverse_stability inv36 invDen36 (36:Fin 88) v invCheck36 invWeight36 hrow R η r gap
    rw [invStar36] at K
    convert K using 1
  · have K:=inverse_stability inv37 invDen37 (37:Fin 88) v invCheck37 invWeight37 hrow R η r gap
    rw [invStar37] at K
    convert K using 1
  · have K:=inverse_stability inv38 invDen38 (38:Fin 88) v invCheck38 invWeight38 hrow R η r gap
    rw [invStar38] at K
    convert K using 1
  · have K:=inverse_stability inv39 invDen39 (39:Fin 88) v invCheck39 invWeight39 hrow R η r gap
    rw [invStar39] at K
    convert K using 1
  · have K:=inverse_stability inv40 invDen40 (40:Fin 88) v invCheck40 invWeight40 hrow R η r gap
    rw [invStar40] at K
    convert K using 1
  · have K:=inverse_stability inv41 invDen41 (41:Fin 88) v invCheck41 invWeight41 hrow R η r gap
    rw [invStar41] at K
    convert K using 1
  · have K:=inverse_stability inv42 invDen42 (42:Fin 88) v invCheck42 invWeight42 hrow R η r gap
    rw [invStar42] at K
    convert K using 1
  · have K:=inverse_stability inv43 invDen43 (43:Fin 88) v invCheck43 invWeight43 hrow R η r gap
    rw [invStar43] at K
    convert K using 1
  · have K:=inverse_stability inv44 invDen44 (44:Fin 88) v invCheck44 invWeight44 hrow R η r gap
    rw [invStar44] at K
    convert K using 1
  · have K:=inverse_stability inv45 invDen45 (45:Fin 88) v invCheck45 invWeight45 hrow R η r gap
    rw [invStar45] at K
    convert K using 1
  · have K:=inverse_stability inv46 invDen46 (46:Fin 88) v invCheck46 invWeight46 hrow R η r gap
    rw [invStar46] at K
    convert K using 1
  · have K:=inverse_stability inv47 invDen47 (47:Fin 88) v invCheck47 invWeight47 hrow R η r gap
    rw [invStar47] at K
    convert K using 1
  · have K:=inverse_stability inv48 invDen48 (48:Fin 88) v invCheck48 invWeight48 hrow R η r gap
    rw [invStar48] at K
    convert K using 1
  · have K:=inverse_stability inv49 invDen49 (49:Fin 88) v invCheck49 invWeight49 hrow R η r gap
    rw [invStar49] at K
    convert K using 1
  · have K:=inverse_stability inv50 invDen50 (50:Fin 88) v invCheck50 invWeight50 hrow R η r gap
    rw [invStar50] at K
    convert K using 1
  · have K:=inverse_stability inv51 invDen51 (51:Fin 88) v invCheck51 invWeight51 hrow R η r gap
    rw [invStar51] at K
    convert K using 1
  · have K:=inverse_stability inv52 invDen52 (52:Fin 88) v invCheck52 invWeight52 hrow R η r gap
    rw [invStar52] at K
    convert K using 1
  · have K:=inverse_stability inv53 invDen53 (53:Fin 88) v invCheck53 invWeight53 hrow R η r gap
    rw [invStar53] at K
    convert K using 1
  · have K:=inverse_stability inv54 invDen54 (54:Fin 88) v invCheck54 invWeight54 hrow R η r gap
    rw [invStar54] at K
    convert K using 1
  · have K:=inverse_stability inv55 invDen55 (55:Fin 88) v invCheck55 invWeight55 hrow R η r gap
    rw [invStar55] at K
    convert K using 1
  · have K:=inverse_stability inv56 invDen56 (56:Fin 88) v invCheck56 invWeight56 hrow R η r gap
    rw [invStar56] at K
    convert K using 1
  · have K:=inverse_stability inv57 invDen57 (57:Fin 88) v invCheck57 invWeight57 hrow R η r gap
    rw [invStar57] at K
    convert K using 1
  · have K:=inverse_stability inv58 invDen58 (58:Fin 88) v invCheck58 invWeight58 hrow R η r gap
    rw [invStar58] at K
    convert K using 1
  · have K:=inverse_stability inv59 invDen59 (59:Fin 88) v invCheck59 invWeight59 hrow R η r gap
    rw [invStar59] at K
    convert K using 1
  · have K:=inverse_stability inv60 invDen60 (60:Fin 88) v invCheck60 invWeight60 hrow R η r gap
    rw [invStar60] at K
    convert K using 1
  · have K:=inverse_stability inv61 invDen61 (61:Fin 88) v invCheck61 invWeight61 hrow R η r gap
    rw [invStar61] at K
    convert K using 1
  · have K:=inverse_stability inv62 invDen62 (62:Fin 88) v invCheck62 invWeight62 hrow R η r gap
    rw [invStar62] at K
    convert K using 1
  · have K:=inverse_stability inv63 invDen63 (63:Fin 88) v invCheck63 invWeight63 hrow R η r gap
    rw [invStar63] at K
    convert K using 1
  · have K:=inverse_stability inv64 invDen64 (64:Fin 88) v invCheck64 invWeight64 hrow R η r gap
    rw [invStar64] at K
    convert K using 1
  · have K:=inverse_stability inv65 invDen65 (65:Fin 88) v invCheck65 invWeight65 hrow R η r gap
    rw [invStar65] at K
    convert K using 1
  · have K:=inverse_stability inv66 invDen66 (66:Fin 88) v invCheck66 invWeight66 hrow R η r gap
    rw [invStar66] at K
    convert K using 1
  · have K:=inverse_stability inv67 invDen67 (67:Fin 88) v invCheck67 invWeight67 hrow R η r gap
    rw [invStar67] at K
    convert K using 1
  · have K:=inverse_stability inv68 invDen68 (68:Fin 88) v invCheck68 invWeight68 hrow R η r gap
    rw [invStar68] at K
    convert K using 1
  · have K:=inverse_stability inv69 invDen69 (69:Fin 88) v invCheck69 invWeight69 hrow R η r gap
    rw [invStar69] at K
    convert K using 1
  · have K:=inverse_stability inv70 invDen70 (70:Fin 88) v invCheck70 invWeight70 hrow R η r gap
    rw [invStar70] at K
    convert K using 1
  · have K:=inverse_stability inv71 invDen71 (71:Fin 88) v invCheck71 invWeight71 hrow R η r gap
    rw [invStar71] at K
    convert K using 1
  · have K:=inverse_stability inv72 invDen72 (72:Fin 88) v invCheck72 invWeight72 hrow R η r gap
    rw [invStar72] at K
    convert K using 1
  · have K:=inverse_stability inv73 invDen73 (73:Fin 88) v invCheck73 invWeight73 hrow R η r gap
    rw [invStar73] at K
    convert K using 1
  · have K:=inverse_stability inv74 invDen74 (74:Fin 88) v invCheck74 invWeight74 hrow R η r gap
    rw [invStar74] at K
    convert K using 1
  · have K:=inverse_stability inv75 invDen75 (75:Fin 88) v invCheck75 invWeight75 hrow R η r gap
    rw [invStar75] at K
    convert K using 1
  · have K:=inverse_stability inv76 invDen76 (76:Fin 88) v invCheck76 invWeight76 hrow R η r gap
    rw [invStar76] at K
    convert K using 1
  · have K:=inverse_stability inv77 invDen77 (77:Fin 88) v invCheck77 invWeight77 hrow R η r gap
    rw [invStar77] at K
    convert K using 1
  · have K:=inverse_stability inv78 invDen78 (78:Fin 88) v invCheck78 invWeight78 hrow R η r gap
    rw [invStar78] at K
    convert K using 1
  · have K:=inverse_stability inv79 invDen79 (79:Fin 88) v invCheck79 invWeight79 hrow R η r gap
    rw [invStar79] at K
    convert K using 1
  · have K:=inverse_stability inv80 invDen80 (80:Fin 88) v invCheck80 invWeight80 hrow R η r gap
    rw [invStar80] at K
    convert K using 1
  · have K:=inverse_stability inv81 invDen81 (81:Fin 88) v invCheck81 invWeight81 hrow R η r gap
    rw [invStar81] at K
    convert K using 1
  · have K:=inverse_stability inv82 invDen82 (82:Fin 88) v invCheck82 invWeight82 hrow R η r gap
    rw [invStar82] at K
    convert K using 1
  · have K:=inverse_stability inv83 invDen83 (83:Fin 88) v invCheck83 invWeight83 hrow R η r gap
    rw [invStar83] at K
    convert K using 1
  · have K:=inverse_stability inv84 invDen84 (84:Fin 88) v invCheck84 invWeight84 hrow R η r gap
    rw [invStar84] at K
    convert K using 1
  · have K:=inverse_stability inv85 invDen85 (85:Fin 88) v invCheck85 invWeight85 hrow R η r gap
    rw [invStar85] at K
    convert K using 1
  · have K:=inverse_stability inv86 invDen86 (86:Fin 88) v invCheck86 invWeight86 hrow R η r gap
    rw [invStar86] at K
    convert K using 1
  · have K:=inverse_stability inv87 invDen87 (87:Fin 88) v invCheck87 invWeight87 hrow R η r gap
    rw [invStar87] at K
    convert K using 1

#print axioms profile42_stable
end
end StrongAverage
end HeterogeneousSure
end OrderValue
