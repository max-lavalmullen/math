import MathProofs.CorrelationGapBlockNearestGroup00
import MathProofs.CorrelationGapBlockNearestGroup01
import MathProofs.CorrelationGapBlockNearestGroup02
import MathProofs.CorrelationGapBlockNearestGroup03
import MathProofs.CorrelationGapBlockNearestGroup04
import MathProofs.CorrelationGapBlockNearestGroup05
import MathProofs.CorrelationGapBlockNearestLarge
import MathProofs.CorrelationGapBlockNearestSizes
import MathProofs.CorrelationGapBlockExceptionFinal
import MathProofs.CorrelationGapBlockExceptionWitness
namespace MathProofs.CorrelationGapBlockGridReduction
open CertPoly
noncomputable section
set_option maxHeartbeats 0
theorem exceptional_nearest:SharpNearest 12 (29744/7):=
  ⟨Small12.exceptional_upper,Small12.exceptional_lower⟩
def finiteK (L:ℕ):ℝ:=
  if L=2 then Finite002.sharpK else
  if L=3 then Finite003.sharpK else
  if L=4 then Finite004.sharpK else
  if L=5 then Finite005.sharpK else
  if L=6 then Finite006.sharpK else
  if L=7 then Finite007.sharpK else
  if L=8 then Finite008.sharpK else
  if L=9 then Finite009.sharpK else
  if L=10 then Finite010.sharpK else
  if L=11 then Finite011.sharpK else
  if L=13 then Finite013.sharpK else
  if L=14 then Finite014.sharpK else
  if L=15 then Finite015.sharpK else
  if L=16 then Finite016.sharpK else
  if L=17 then Finite017.sharpK else
  if L=18 then Finite018.sharpK else
  if L=19 then Finite019.sharpK else
  if L=20 then Finite020.sharpK else
  if L=21 then Finite021.sharpK else
  if L=22 then Finite022.sharpK else
  if L=23 then Finite023.sharpK else
  if L=24 then Finite024.sharpK else
  if L=25 then Finite025.sharpK else
  if L=26 then Finite026.sharpK else
  if L=27 then Finite027.sharpK else
  if L=28 then Finite028.sharpK else
  if L=29 then Finite029.sharpK else
  if L=30 then Finite030.sharpK else
  if L=31 then Finite031.sharpK else
  if L=32 then Finite032.sharpK else
  if L=33 then Finite033.sharpK else
  if L=34 then Finite034.sharpK else
  if L=35 then Finite035.sharpK else
  if L=36 then Finite036.sharpK else
  if L=37 then Finite037.sharpK else
  if L=38 then Finite038.sharpK else
  if L=39 then Finite039.sharpK else
  if L=40 then Finite040.sharpK else
  if L=41 then Finite041.sharpK else
  if L=42 then Finite042.sharpK else
  if L=43 then Finite043.sharpK else
  if L=44 then Finite044.sharpK else
  if L=45 then Finite045.sharpK else
  if L=46 then Finite046.sharpK else
  if L=47 then Finite047.sharpK else
  if L=48 then Finite048.sharpK else
  if L=49 then Finite049.sharpK else
  if L=50 then Finite050.sharpK else
  if L=51 then Finite051.sharpK else
  if L=52 then Finite052.sharpK else
  if L=53 then Finite053.sharpK else
  if L=54 then Finite054.sharpK else
  if L=55 then Finite055.sharpK else
  if L=56 then Finite056.sharpK else
  if L=57 then Finite057.sharpK else
  if L=58 then Finite058.sharpK else
  if L=59 then Finite059.sharpK else
  if L=60 then Finite060.sharpK else
  if L=61 then Finite061.sharpK else
  if L=62 then Finite062.sharpK else
  if L=63 then Finite063.sharpK else
  if L=64 then Finite064.sharpK else
  if L=65 then Finite065.sharpK else
  if L=66 then Finite066.sharpK else
  if L=67 then Finite067.sharpK else
  if L=68 then Finite068.sharpK else
  if L=69 then Finite069.sharpK else
  if L=70 then Finite070.sharpK else
  if L=71 then Finite071.sharpK else
  if L=83 then Finite083.sharpK else
  if L=104 then Finite104.sharpK else
  if L=125 then Finite125.sharpK else
  0
theorem finite_nearest (L:ℕ)(H:(2≤L ∧ L≤71 ∧ L≠12) ∨ L=83 ∨ L=104 ∨ L=125):SharpNearest L (finiteK L):=by
  rcases H with ⟨h1,h2,h3⟩|rfl|rfl|rfl
  · interval_cases L
    · exact Finite002.nearest
    · exact Finite003.nearest
    · exact Finite004.nearest
    · exact Finite005.nearest
    · exact Finite006.nearest
    · exact Finite007.nearest
    · exact Finite008.nearest
    · exact Finite009.nearest
    · exact Finite010.nearest
    · exact Finite011.nearest
    · omega
    · exact Finite013.nearest
    · exact Finite014.nearest
    · exact Finite015.nearest
    · exact Finite016.nearest
    · exact Finite017.nearest
    · exact Finite018.nearest
    · exact Finite019.nearest
    · exact Finite020.nearest
    · exact Finite021.nearest
    · exact Finite022.nearest
    · exact Finite023.nearest
    · exact Finite024.nearest
    · exact Finite025.nearest
    · exact Finite026.nearest
    · exact Finite027.nearest
    · exact Finite028.nearest
    · exact Finite029.nearest
    · exact Finite030.nearest
    · exact Finite031.nearest
    · exact Finite032.nearest
    · exact Finite033.nearest
    · exact Finite034.nearest
    · exact Finite035.nearest
    · exact Finite036.nearest
    · exact Finite037.nearest
    · exact Finite038.nearest
    · exact Finite039.nearest
    · exact Finite040.nearest
    · exact Finite041.nearest
    · exact Finite042.nearest
    · exact Finite043.nearest
    · exact Finite044.nearest
    · exact Finite045.nearest
    · exact Finite046.nearest
    · exact Finite047.nearest
    · exact Finite048.nearest
    · exact Finite049.nearest
    · exact Finite050.nearest
    · exact Finite051.nearest
    · exact Finite052.nearest
    · exact Finite053.nearest
    · exact Finite054.nearest
    · exact Finite055.nearest
    · exact Finite056.nearest
    · exact Finite057.nearest
    · exact Finite058.nearest
    · exact Finite059.nearest
    · exact Finite060.nearest
    · exact Finite061.nearest
    · exact Finite062.nearest
    · exact Finite063.nearest
    · exact Finite064.nearest
    · exact Finite065.nearest
    · exact Finite066.nearest
    · exact Finite067.nearest
    · exact Finite068.nearest
    · exact Finite069.nearest
    · exact Finite070.nearest
    · exact Finite071.nearest
  · exact Finite083.nearest
  · exact Finite104.nearest
  · exact Finite125.nearest
theorem sharp_nearest_exists_all_sizes (L:ℕ)(hL:0<L):∃K,SharpNearest L K:=by
  rcases all_sizes_covered L hL with rfl|rfl|H|⟨r,n,rfl⟩
  · exact ⟨4,binary_nearest⟩
  · exact ⟨29744/7,exceptional_nearest⟩
  · exact ⟨finiteK L,finite_nearest L H⟩
  · exact ⟨largeK r n,large_nearest r n⟩

#print axioms finite_nearest
#print axioms large_nearest
#print axioms all_sizes_covered
#print axioms sharp_nearest_exists_all_sizes
end
end MathProofs.CorrelationGapBlockGridReduction
