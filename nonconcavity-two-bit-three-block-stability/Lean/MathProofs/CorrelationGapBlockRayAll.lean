import MathProofs.CorrelationGapBlockRayGroupLarge00
import MathProofs.CorrelationGapBlockRayGroupLarge01
import MathProofs.CorrelationGapBlockRayGroupLarge02
import MathProofs.CorrelationGapBlockRayGroupFinite00
import MathProofs.CorrelationGapBlockRayGroupFinite01
import MathProofs.CorrelationGapBlockRayGroupFinite02
import MathProofs.CorrelationGapBlockRayGroupFinite03
import MathProofs.CorrelationGapBlockRayGroupFinite04
import MathProofs.CorrelationGapBlockRayGroupFinite05
import MathProofs.CorrelationGapBlockNearestAll
import MathProofs.CorrelationGapBlockExceptionPolygon
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
noncomputable section
set_option maxHeartbeats 0

def RayClassExists (L:ℕ):Prop:=
  ∃K:ℝ,∃c:Fin 4→SortedGrid L,∃w:Fin 4→ℝ,∃v:SortedGrid L,
    SharpNearest L K∧SharpRayClass L K c w v
theorem finite_ray_class (L:ℕ)(H:(2≤L ∧ L≤71 ∧ L≠12) ∨ L=83 ∨ L=104 ∨ L=125):RayClassExists L:=by
  rcases H with ⟨h1,h2,h3⟩|rfl|rfl|rfl
  · interval_cases L
    · exact ⟨Finite002.sharpK,Finite002.c,Finite002.w,Finite002.vstar,Finite002.nearest,Finite002.actual_ray_class⟩
    · exact ⟨Finite003.sharpK,Finite003.c,Finite003.w,Finite003.vstar,Finite003.nearest,Finite003.actual_ray_class⟩
    · exact ⟨Finite004.sharpK,Finite004.c,Finite004.w,Finite004.vstar,Finite004.nearest,Finite004.actual_ray_class⟩
    · exact ⟨Finite005.sharpK,Finite005.c,Finite005.w,Finite005.vstar,Finite005.nearest,Finite005.actual_ray_class⟩
    · exact ⟨Finite006.sharpK,Finite006.c,Finite006.w,Finite006.vstar,Finite006.nearest,Finite006.actual_ray_class⟩
    · exact ⟨Finite007.sharpK,Finite007.c,Finite007.w,Finite007.vstar,Finite007.nearest,Finite007.actual_ray_class⟩
    · exact ⟨Finite008.sharpK,Finite008.c,Finite008.w,Finite008.vstar,Finite008.nearest,Finite008.actual_ray_class⟩
    · exact ⟨Finite009.sharpK,Finite009.c,Finite009.w,Finite009.vstar,Finite009.nearest,Finite009.actual_ray_class⟩
    · exact ⟨Finite010.sharpK,Finite010.c,Finite010.w,Finite010.vstar,Finite010.nearest,Finite010.actual_ray_class⟩
    · exact ⟨Finite011.sharpK,Finite011.c,Finite011.w,Finite011.vstar,Finite011.nearest,Finite011.actual_ray_class⟩
    · omega
    · exact ⟨Finite013.sharpK,Finite013.c,Finite013.w,Finite013.vstar,Finite013.nearest,Finite013.actual_ray_class⟩
    · exact ⟨Finite014.sharpK,Finite014.c,Finite014.w,Finite014.vstar,Finite014.nearest,Finite014.actual_ray_class⟩
    · exact ⟨Finite015.sharpK,Finite015.c,Finite015.w,Finite015.vstar,Finite015.nearest,Finite015.actual_ray_class⟩
    · exact ⟨Finite016.sharpK,Finite016.c,Finite016.w,Finite016.vstar,Finite016.nearest,Finite016.actual_ray_class⟩
    · exact ⟨Finite017.sharpK,Finite017.c,Finite017.w,Finite017.vstar,Finite017.nearest,Finite017.actual_ray_class⟩
    · exact ⟨Finite018.sharpK,Finite018.c,Finite018.w,Finite018.vstar,Finite018.nearest,Finite018.actual_ray_class⟩
    · exact ⟨Finite019.sharpK,Finite019.c,Finite019.w,Finite019.vstar,Finite019.nearest,Finite019.actual_ray_class⟩
    · exact ⟨Finite020.sharpK,Finite020.c,Finite020.w,Finite020.vstar,Finite020.nearest,Finite020.actual_ray_class⟩
    · exact ⟨Finite021.sharpK,Finite021.c,Finite021.w,Finite021.vstar,Finite021.nearest,Finite021.actual_ray_class⟩
    · exact ⟨Finite022.sharpK,Finite022.c,Finite022.w,Finite022.vstar,Finite022.nearest,Finite022.actual_ray_class⟩
    · exact ⟨Finite023.sharpK,Finite023.c,Finite023.w,Finite023.vstar,Finite023.nearest,Finite023.actual_ray_class⟩
    · exact ⟨Finite024.sharpK,Finite024.c,Finite024.w,Finite024.vstar,Finite024.nearest,Finite024.actual_ray_class⟩
    · exact ⟨Finite025.sharpK,Finite025.c,Finite025.w,Finite025.vstar,Finite025.nearest,Finite025.actual_ray_class⟩
    · exact ⟨Finite026.sharpK,Finite026.c,Finite026.w,Finite026.vstar,Finite026.nearest,Finite026.actual_ray_class⟩
    · exact ⟨Finite027.sharpK,Finite027.c,Finite027.w,Finite027.vstar,Finite027.nearest,Finite027.actual_ray_class⟩
    · exact ⟨Finite028.sharpK,Finite028.c,Finite028.w,Finite028.vstar,Finite028.nearest,Finite028.actual_ray_class⟩
    · exact ⟨Finite029.sharpK,Finite029.c,Finite029.w,Finite029.vstar,Finite029.nearest,Finite029.actual_ray_class⟩
    · exact ⟨Finite030.sharpK,Finite030.c,Finite030.w,Finite030.vstar,Finite030.nearest,Finite030.actual_ray_class⟩
    · exact ⟨Finite031.sharpK,Finite031.c,Finite031.w,Finite031.vstar,Finite031.nearest,Finite031.actual_ray_class⟩
    · exact ⟨Finite032.sharpK,Finite032.c,Finite032.w,Finite032.vstar,Finite032.nearest,Finite032.actual_ray_class⟩
    · exact ⟨Finite033.sharpK,Finite033.c,Finite033.w,Finite033.vstar,Finite033.nearest,Finite033.actual_ray_class⟩
    · exact ⟨Finite034.sharpK,Finite034.c,Finite034.w,Finite034.vstar,Finite034.nearest,Finite034.actual_ray_class⟩
    · exact ⟨Finite035.sharpK,Finite035.c,Finite035.w,Finite035.vstar,Finite035.nearest,Finite035.actual_ray_class⟩
    · exact ⟨Finite036.sharpK,Finite036.c,Finite036.w,Finite036.vstar,Finite036.nearest,Finite036.actual_ray_class⟩
    · exact ⟨Finite037.sharpK,Finite037.c,Finite037.w,Finite037.vstar,Finite037.nearest,Finite037.actual_ray_class⟩
    · exact ⟨Finite038.sharpK,Finite038.c,Finite038.w,Finite038.vstar,Finite038.nearest,Finite038.actual_ray_class⟩
    · exact ⟨Finite039.sharpK,Finite039.c,Finite039.w,Finite039.vstar,Finite039.nearest,Finite039.actual_ray_class⟩
    · exact ⟨Finite040.sharpK,Finite040.c,Finite040.w,Finite040.vstar,Finite040.nearest,Finite040.actual_ray_class⟩
    · exact ⟨Finite041.sharpK,Finite041.c,Finite041.w,Finite041.vstar,Finite041.nearest,Finite041.actual_ray_class⟩
    · exact ⟨Finite042.sharpK,Finite042.c,Finite042.w,Finite042.vstar,Finite042.nearest,Finite042.actual_ray_class⟩
    · exact ⟨Finite043.sharpK,Finite043.c,Finite043.w,Finite043.vstar,Finite043.nearest,Finite043.actual_ray_class⟩
    · exact ⟨Finite044.sharpK,Finite044.c,Finite044.w,Finite044.vstar,Finite044.nearest,Finite044.actual_ray_class⟩
    · exact ⟨Finite045.sharpK,Finite045.c,Finite045.w,Finite045.vstar,Finite045.nearest,Finite045.actual_ray_class⟩
    · exact ⟨Finite046.sharpK,Finite046.c,Finite046.w,Finite046.vstar,Finite046.nearest,Finite046.actual_ray_class⟩
    · exact ⟨Finite047.sharpK,Finite047.c,Finite047.w,Finite047.vstar,Finite047.nearest,Finite047.actual_ray_class⟩
    · exact ⟨Finite048.sharpK,Finite048.c,Finite048.w,Finite048.vstar,Finite048.nearest,Finite048.actual_ray_class⟩
    · exact ⟨Finite049.sharpK,Finite049.c,Finite049.w,Finite049.vstar,Finite049.nearest,Finite049.actual_ray_class⟩
    · exact ⟨Finite050.sharpK,Finite050.c,Finite050.w,Finite050.vstar,Finite050.nearest,Finite050.actual_ray_class⟩
    · exact ⟨Finite051.sharpK,Finite051.c,Finite051.w,Finite051.vstar,Finite051.nearest,Finite051.actual_ray_class⟩
    · exact ⟨Finite052.sharpK,Finite052.c,Finite052.w,Finite052.vstar,Finite052.nearest,Finite052.actual_ray_class⟩
    · exact ⟨Finite053.sharpK,Finite053.c,Finite053.w,Finite053.vstar,Finite053.nearest,Finite053.actual_ray_class⟩
    · exact ⟨Finite054.sharpK,Finite054.c,Finite054.w,Finite054.vstar,Finite054.nearest,Finite054.actual_ray_class⟩
    · exact ⟨Finite055.sharpK,Finite055.c,Finite055.w,Finite055.vstar,Finite055.nearest,Finite055.actual_ray_class⟩
    · exact ⟨Finite056.sharpK,Finite056.c,Finite056.w,Finite056.vstar,Finite056.nearest,Finite056.actual_ray_class⟩
    · exact ⟨Finite057.sharpK,Finite057.c,Finite057.w,Finite057.vstar,Finite057.nearest,Finite057.actual_ray_class⟩
    · exact ⟨Finite058.sharpK,Finite058.c,Finite058.w,Finite058.vstar,Finite058.nearest,Finite058.actual_ray_class⟩
    · exact ⟨Finite059.sharpK,Finite059.c,Finite059.w,Finite059.vstar,Finite059.nearest,Finite059.actual_ray_class⟩
    · exact ⟨Finite060.sharpK,Finite060.c,Finite060.w,Finite060.vstar,Finite060.nearest,Finite060.actual_ray_class⟩
    · exact ⟨Finite061.sharpK,Finite061.c,Finite061.w,Finite061.vstar,Finite061.nearest,Finite061.actual_ray_class⟩
    · exact ⟨Finite062.sharpK,Finite062.c,Finite062.w,Finite062.vstar,Finite062.nearest,Finite062.actual_ray_class⟩
    · exact ⟨Finite063.sharpK,Finite063.c,Finite063.w,Finite063.vstar,Finite063.nearest,Finite063.actual_ray_class⟩
    · exact ⟨Finite064.sharpK,Finite064.c,Finite064.w,Finite064.vstar,Finite064.nearest,Finite064.actual_ray_class⟩
    · exact ⟨Finite065.sharpK,Finite065.c,Finite065.w,Finite065.vstar,Finite065.nearest,Finite065.actual_ray_class⟩
    · exact ⟨Finite066.sharpK,Finite066.c,Finite066.w,Finite066.vstar,Finite066.nearest,Finite066.actual_ray_class⟩
    · exact ⟨Finite067.sharpK,Finite067.c,Finite067.w,Finite067.vstar,Finite067.nearest,Finite067.actual_ray_class⟩
    · exact ⟨Finite068.sharpK,Finite068.c,Finite068.w,Finite068.vstar,Finite068.nearest,Finite068.actual_ray_class⟩
    · exact ⟨Finite069.sharpK,Finite069.c,Finite069.w,Finite069.vstar,Finite069.nearest,Finite069.actual_ray_class⟩
    · exact ⟨Finite070.sharpK,Finite070.c,Finite070.w,Finite070.vstar,Finite070.nearest,Finite070.actual_ray_class⟩
    · exact ⟨Finite071.sharpK,Finite071.c,Finite071.w,Finite071.vstar,Finite071.nearest,Finite071.actual_ray_class⟩
  · exact ⟨Finite083.sharpK,Finite083.c,Finite083.w,Finite083.vstar,Finite083.nearest,Finite083.actual_ray_class⟩
  · exact ⟨Finite104.sharpK,Finite104.c,Finite104.w,Finite104.vstar,Finite104.nearest,Finite104.actual_ray_class⟩
  · exact ⟨Finite125.sharpK,Finite125.c,Finite125.w,Finite125.vstar,Finite125.nearest,Finite125.actual_ray_class⟩
theorem eventual_ray_class (r:Fin 21)(n:ℕ):RayClassExists (largeL r n):=by
  fin_cases r
  · exact ⟨Stability00.sharpK n,Stability00.c n,Stability00.w n,Stability00.vstar n,large_nearest 0 n,Stability00.actual_ray_class n⟩
  · exact ⟨Stability01.sharpK n,Stability01.c n,Stability01.w n,Stability01.vstar n,large_nearest 1 n,Stability01.actual_ray_class n⟩
  · exact ⟨Stability02.sharpK n,Stability02.c n,Stability02.w n,Stability02.vstar n,large_nearest 2 n,Stability02.actual_ray_class n⟩
  · exact ⟨Stability03.sharpK n,Stability03.c n,Stability03.w n,Stability03.vstar n,large_nearest 3 n,Stability03.actual_ray_class n⟩
  · exact ⟨Stability04.sharpK n,Stability04.c n,Stability04.w n,Stability04.vstar n,large_nearest 4 n,Stability04.actual_ray_class n⟩
  · exact ⟨Stability05.sharpK n,Stability05.c n,Stability05.w n,Stability05.vstar n,large_nearest 5 n,Stability05.actual_ray_class n⟩
  · exact ⟨Stability06.sharpK n,Stability06.c n,Stability06.w n,Stability06.vstar n,large_nearest 6 n,Stability06.actual_ray_class n⟩
  · exact ⟨Stability07.sharpK n,Stability07.c n,Stability07.w n,Stability07.vstar n,large_nearest 7 n,Stability07.actual_ray_class n⟩
  · exact ⟨Stability08.sharpK n,Stability08.c n,Stability08.w n,Stability08.vstar n,large_nearest 8 n,Stability08.actual_ray_class n⟩
  · exact ⟨Stability09.sharpK n,Stability09.c n,Stability09.w n,Stability09.vstar n,large_nearest 9 n,Stability09.actual_ray_class n⟩
  · exact ⟨Stability10.sharpK n,Stability10.c n,Stability10.w n,Stability10.vstar n,large_nearest 10 n,Stability10.actual_ray_class n⟩
  · exact ⟨Stability11.sharpK n,Stability11.c n,Stability11.w n,Stability11.vstar n,large_nearest 11 n,Stability11.actual_ray_class n⟩
  · exact ⟨Stability12.sharpK n,Stability12.c n,Stability12.w n,Stability12.vstar n,large_nearest 12 n,Stability12.actual_ray_class n⟩
  · exact ⟨Stability13.sharpK n,Stability13.c n,Stability13.w n,Stability13.vstar n,large_nearest 13 n,Stability13.actual_ray_class n⟩
  · exact ⟨Stability14.sharpK n,Stability14.c n,Stability14.w n,Stability14.vstar n,large_nearest 14 n,Stability14.actual_ray_class n⟩
  · exact ⟨Stability15.sharpK n,Stability15.c n,Stability15.w n,Stability15.vstar n,large_nearest 15 n,Stability15.actual_ray_class n⟩
  · exact ⟨Stability16.sharpK n,Stability16.c n,Stability16.w n,Stability16.vstar n,large_nearest 16 n,Stability16.actual_ray_class n⟩
  · exact ⟨Stability17.sharpK n,Stability17.c n,Stability17.w n,Stability17.vstar n,large_nearest 17 n,Stability17.actual_ray_class n⟩
  · exact ⟨Stability18.sharpK n,Stability18.c n,Stability18.w n,Stability18.vstar n,large_nearest 18 n,Stability18.actual_ray_class n⟩
  · exact ⟨Stability19.sharpK n,Stability19.c n,Stability19.w n,Stability19.vstar n,large_nearest 19 n,Stability19.actual_ray_class n⟩
  · exact ⟨Stability20.sharpK n,Stability20.c n,Stability20.w n,Stability20.vstar n,large_nearest 20 n,Stability20.actual_ray_class n⟩
theorem all_nonexceptional_ray_classes (L:ℕ)(H:1<L)(H':L≠12):RayClassExists L:=by
  rcases all_sizes_covered L (by omega) with E|E|F|⟨r,n,E⟩
  · omega
  · omega
  · exact finite_ray_class L F
  · rw [E]
    exact eventual_ray_class r n
theorem exceptional_attainer_polygon (q:Law (Ground 3 12))(hq:IsPI q (fun _=>1/3)):
    SharpAttainer 12 (29744/7) q↔
      ∃t ε:ℝ,(∀i,0≤Small12.sixWeights t ε i)∧
        gridProb q=Small12.sixMass (Small12.sixWeights t ε):=
  Small12.exceptional_polygon q hq
#print axioms finite_ray_class
#print axioms eventual_ray_class
#print axioms all_nonexceptional_ray_classes
#print axioms exceptional_attainer_polygon
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly
