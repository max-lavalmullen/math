import MathProofs.OrderValueStrongAverage.StabilityCol00
import MathProofs.OrderValueStrongAverage.StabilityCol01
import MathProofs.OrderValueStrongAverage.StabilityCol02
import MathProofs.OrderValueStrongAverage.StabilityCol03
import MathProofs.OrderValueStrongAverage.StabilityCol04
import MathProofs.OrderValueStrongAverage.StabilityCol05
import MathProofs.OrderValueStrongAverage.StabilityCol06
import MathProofs.OrderValueStrongAverage.StabilityCol07
import MathProofs.OrderValueStrongAverage.StabilityCol08
import MathProofs.OrderValueStrongAverage.StabilityCol09
import MathProofs.OrderValueStrongAverage.StabilityCol10
import MathProofs.OrderValueStrongAverage.StabilityCol11
import MathProofs.OrderValueStrongAverage.StabilityCol12
import MathProofs.OrderValueStrongAverage.StabilityCol13
import MathProofs.OrderValueStrongAverage.StabilityCol14
import MathProofs.OrderValueStrongAverage.StabilityCol15
import MathProofs.OrderValueStrongAverage.StabilityCol16
import MathProofs.OrderValueStrongAverage.StabilityCol17
import MathProofs.OrderValueStrongAverage.StabilityCol18
import MathProofs.OrderValueStrongAverage.StabilityCol19
import MathProofs.OrderValueStrongAverage.StabilityCol20
import MathProofs.OrderValueStrongAverage.StabilityCol21
import MathProofs.OrderValueStrongAverage.StabilityCol22
import MathProofs.OrderValueStrongAverage.StabilityCol23
import MathProofs.OrderValueStrongAverage.StabilityCol24
import MathProofs.OrderValueStrongAverage.StabilityCol25
import MathProofs.OrderValueStrongAverage.StabilityCol26
import MathProofs.OrderValueStrongAverage.StabilityCol27
import MathProofs.OrderValueStrongAverage.StabilityCol28
import MathProofs.OrderValueStrongAverage.StabilityCol29
import MathProofs.OrderValueStrongAverage.StabilityCol30
import MathProofs.OrderValueStrongAverage.StabilityCol31
import MathProofs.OrderValueStrongAverage.StabilityCol32
import MathProofs.OrderValueStrongAverage.StabilityCol33
import MathProofs.OrderValueStrongAverage.StabilityCol34
import MathProofs.OrderValueStrongAverage.StabilityCol35
import MathProofs.OrderValueStrongAverage.StabilityCol36
import MathProofs.OrderValueStrongAverage.StabilityCol37
import MathProofs.OrderValueStrongAverage.StabilityCol38
import MathProofs.OrderValueStrongAverage.StabilityCol39
import MathProofs.OrderValueStrongAverage.StabilityCol40
import MathProofs.OrderValueStrongAverage.StabilityCol41
import MathProofs.OrderValueStrongAverage.StabilityCol42
import MathProofs.OrderValueStrongAverage.StabilityCol43
import MathProofs.OrderValueStrongAverage.StabilityCol44
import MathProofs.OrderValueStrongAverage.StabilityCol45
import MathProofs.OrderValueStrongAverage.StabilityCol46
import MathProofs.OrderValueStrongAverage.StabilityCol47
import MathProofs.OrderValueStrongAverage.StabilityCol48
import MathProofs.OrderValueStrongAverage.StabilityCol49
import MathProofs.OrderValueStrongAverage.StabilityCol50
import MathProofs.OrderValueStrongAverage.StabilityCol51
import MathProofs.OrderValueStrongAverage.StabilityCol52
import MathProofs.OrderValueStrongAverage.StabilityCol53
import MathProofs.OrderValueStrongAverage.StabilityCol54
import MathProofs.OrderValueStrongAverage.StabilityCol55
import MathProofs.OrderValueStrongAverage.StabilityCol56
import MathProofs.OrderValueStrongAverage.StabilityCol57
import MathProofs.OrderValueStrongAverage.StabilityCol58
import MathProofs.OrderValueStrongAverage.StabilityCol59
import MathProofs.OrderValueStrongAverage.StabilityCol60
import MathProofs.OrderValueStrongAverage.StabilityCol61
import MathProofs.OrderValueStrongAverage.StabilityCol62
import MathProofs.OrderValueStrongAverage.StabilityCol63
import MathProofs.OrderValueStrongAverage.StabilityCol64
import MathProofs.OrderValueStrongAverage.StabilityCol65
import MathProofs.OrderValueStrongAverage.StabilityCol66
import MathProofs.OrderValueStrongAverage.StabilityCol67
import MathProofs.OrderValueStrongAverage.StabilityCol68
import MathProofs.OrderValueStrongAverage.StabilityCol69
import MathProofs.OrderValueStrongAverage.StabilityCol70
import MathProofs.OrderValueStrongAverage.StabilityCol71
import MathProofs.OrderValueStrongAverage.StabilityCol72
import MathProofs.OrderValueStrongAverage.StabilityCol73
import MathProofs.OrderValueStrongAverage.StabilityCol74
import MathProofs.OrderValueStrongAverage.StabilityCol75
import MathProofs.OrderValueStrongAverage.StabilityCol76
import MathProofs.OrderValueStrongAverage.StabilityCol77
import MathProofs.OrderValueStrongAverage.StabilityCol78
import MathProofs.OrderValueStrongAverage.StabilityCol79
import MathProofs.OrderValueStrongAverage.StabilityCol80
import MathProofs.OrderValueStrongAverage.StabilityCol81
import MathProofs.OrderValueStrongAverage.StabilityCol82
import MathProofs.OrderValueStrongAverage.StabilityCol83
import MathProofs.OrderValueStrongAverage.StabilityCol84
import MathProofs.OrderValueStrongAverage.StabilityCol85
import MathProofs.OrderValueStrongAverage.StabilityCol86
import MathProofs.OrderValueStrongAverage.StabilityCol87
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def allCols : Fin 88→List (Fin 88×ℤ) := ![col0, col1, col2, col3, col4, col5, col6, col7, col8, col9, col10, col11, col12, col13, col14, col15, col16, col17, col18, col19, col20, col21, col22, col23, col24, col25, col26, col27, col28, col29, col30, col31, col32, col33, col34, col35, col36, col37, col38, col39, col40, col41, col42, col43, col44, col45, col46, col47, col48, col49, col50, col51, col52, col53, col54, col55, col56, col57, col58, col59, col60, col61, col62, col63, col64, col65, col66, col67, col68, col69, col70, col71, col72, col73, col74, col75, col76, col77, col78, col79, col80, col81, col82, col83, col84, col85, col86, col87]
def allColDen : Fin 88→ℕ := ![colDen0, colDen1, colDen2, colDen3, colDen4, colDen5, colDen6, colDen7, colDen8, colDen9, colDen10, colDen11, colDen12, colDen13, colDen14, colDen15, colDen16, colDen17, colDen18, colDen19, colDen20, colDen21, colDen22, colDen23, colDen24, colDen25, colDen26, colDen27, colDen28, colDen29, colDen30, colDen31, colDen32, colDen33, colDen34, colDen35, colDen36, colDen37, colDen38, colDen39, colDen40, colDen41, colDen42, colDen43, colDen44, colDen45, colDen46, colDen47, colDen48, colDen49, colDen50, colDen51, colDen52, colDen53, colDen54, colDen55, colDen56, colDen57, colDen58, colDen59, colDen60, colDen61, colDen62, colDen63, colDen64, colDen65, colDen66, colDen67, colDen68, colDen69, colDen70, colDen71, colDen72, colDen73, colDen74, colDen75, colDen76, colDen77, colDen78, colDen79, colDen80, colDen81, colDen82, colDen83, colDen84, colDen85, colDen86, colDen87]
theorem allColValid (i:Fin 88):colValid (allCols i) (allColDen i) i:=by
  fin_cases i
  · exact colValid0
  · exact colValid1
  · exact colValid2
  · exact colValid3
  · exact colValid4
  · exact colValid5
  · exact colValid6
  · exact colValid7
  · exact colValid8
  · exact colValid9
  · exact colValid10
  · exact colValid11
  · exact colValid12
  · exact colValid13
  · exact colValid14
  · exact colValid15
  · exact colValid16
  · exact colValid17
  · exact colValid18
  · exact colValid19
  · exact colValid20
  · exact colValid21
  · exact colValid22
  · exact colValid23
  · exact colValid24
  · exact colValid25
  · exact colValid26
  · exact colValid27
  · exact colValid28
  · exact colValid29
  · exact colValid30
  · exact colValid31
  · exact colValid32
  · exact colValid33
  · exact colValid34
  · exact colValid35
  · exact colValid36
  · exact colValid37
  · exact colValid38
  · exact colValid39
  · exact colValid40
  · exact colValid41
  · exact colValid42
  · exact colValid43
  · exact colValid44
  · exact colValid45
  · exact colValid46
  · exact colValid47
  · exact colValid48
  · exact colValid49
  · exact colValid50
  · exact colValid51
  · exact colValid52
  · exact colValid53
  · exact colValid54
  · exact colValid55
  · exact colValid56
  · exact colValid57
  · exact colValid58
  · exact colValid59
  · exact colValid60
  · exact colValid61
  · exact colValid62
  · exact colValid63
  · exact colValid64
  · exact colValid65
  · exact colValid66
  · exact colValid67
  · exact colValid68
  · exact colValid69
  · exact colValid70
  · exact colValid71
  · exact colValid72
  · exact colValid73
  · exact colValid74
  · exact colValid75
  · exact colValid76
  · exact colValid77
  · exact colValid78
  · exact colValid79
  · exact colValid80
  · exact colValid81
  · exact colValid82
  · exact colValid83
  · exact colValid84
  · exact colValid85
  · exact colValid86
  · exact colValid87

end
end StrongAverage
end HeterogeneousSure
end OrderValue
