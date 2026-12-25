import MathProofs.OrderValueStrongAverage.MultiAffine54Rows00
import MathProofs.OrderValueStrongAverage.MultiAffine54Rows01
import MathProofs.OrderValueStrongAverage.MultiAffine54Rows02
import MathProofs.OrderValueStrongAverage.MultiAffine54Rows03
import MathProofs.OrderValueStrongAverage.MultiAffine54Rows04
import MathProofs.OrderValueStrongAverage.MultiAffine54Rows05
import MathProofs.OrderValueStrongAverage.MultiAffine54Rows06
import MathProofs.OrderValueStrongAverage.MultiAffine54Rows07
import MathProofs.OrderValueStrongAverage.MultiAffine54Rows08
import MathProofs.OrderValueStrongAverage.MultiAffine54Rows09
import MathProofs.OrderValueStrongAverage.MultiAffine54Rows10
import MathProofs.OrderValueStrongAverage.MultiAffine54Rows11
import MathProofs.OrderValueStrongAverage.MultiAffine54Rows12
import MathProofs.OrderValueStrongAverage.MultiAffine54Rows13
import MathProofs.OrderValueStrongAverage.MultiAffine54Rows14
import MathProofs.OrderValueStrongAverage.MultiAffine54Rows15
import MathProofs.OrderValueStrongAverage.MultiAffine54Rows16
import MathProofs.OrderValueStrongAverage.MultiAffine54Rows17
import MathProofs.OrderValueStrongAverage.MultiAffine54Rows18
import MathProofs.OrderValueStrongAverage.MultiAffine54Rows19
import MathProofs.OrderValueStrongAverage.MultiAffine54Rows20
import MathProofs.OrderValueStrongAverage.MultiAffine54Rows21
import MathProofs.OrderValueStrongAverage.MultiAffine54Rows22
import MathProofs.OrderValueStrongAverage.MultiAffine54Rows23
import MathProofs.OrderValueStrongAverage.MultiAffine54Rows24
import MathProofs.OrderValueStrongAverage.MultiAffine54Rows25
import MathProofs.OrderValueStrongAverage.MultiAffine54Rows26
import MathProofs.OrderValueStrongAverage.MultiAffine54Rows27
import MathProofs.OrderValueStrongAverage.MultiAffine54Rows28
import MathProofs.OrderValueStrongAverage.MultiAffine54Rows29
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
namespace MultiAffine54
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem tuple_checks (i0:Fin 15)(i1:Fin 2)(i2:Fin 2)(i3:Fin 2)(i4:Fin 38):check ![i0.val, i1.val, i2.val, i3.val, i4.val]:=by
  fin_cases i0
  all_goals fin_cases i1
  all_goals fin_cases i2
  all_goals fin_cases i3
  · exact row_0 i4
  · exact row_1 i4
  · exact row_2 i4
  · exact row_3 i4
  · exact row_4 i4
  · exact row_5 i4
  · exact row_6 i4
  · exact row_7 i4
  · exact row_8 i4
  · exact row_9 i4
  · exact row_10 i4
  · exact row_11 i4
  · exact row_12 i4
  · exact row_13 i4
  · exact row_14 i4
  · exact row_15 i4
  · exact row_16 i4
  · exact row_17 i4
  · exact row_18 i4
  · exact row_19 i4
  · exact row_20 i4
  · exact row_21 i4
  · exact row_22 i4
  · exact row_23 i4
  · exact row_24 i4
  · exact row_25 i4
  · exact row_26 i4
  · exact row_27 i4
  · exact row_28 i4
  · exact row_29 i4
  · exact row_30 i4
  · exact row_31 i4
  · exact row_32 i4
  · exact row_33 i4
  · exact row_34 i4
  · exact row_35 i4
  · exact row_36 i4
  · exact row_37 i4
  · exact row_38 i4
  · exact row_39 i4
  · exact row_40 i4
  · exact row_41 i4
  · exact row_42 i4
  · exact row_43 i4
  · exact row_44 i4
  · exact row_45 i4
  · exact row_46 i4
  · exact row_47 i4
  · exact row_48 i4
  · exact row_49 i4
  · exact row_50 i4
  · exact row_51 i4
  · exact row_52 i4
  · exact row_53 i4
  · exact row_54 i4
  · exact row_55 i4
  · exact row_56 i4
  · exact row_57 i4
  · exact row_58 i4
  · exact row_59 i4
  · exact row_60 i4
  · exact row_61 i4
  · exact row_62 i4
  · exact row_63 i4
  · exact row_64 i4
  · exact row_65 i4
  · exact row_66 i4
  · exact row_67 i4
  · exact row_68 i4
  · exact row_69 i4
  · exact row_70 i4
  · exact row_71 i4
  · exact row_72 i4
  · exact row_73 i4
  · exact row_74 i4
  · exact row_75 i4
  · exact row_76 i4
  · exact row_77 i4
  · exact row_78 i4
  · exact row_79 i4
  · exact row_80 i4
  · exact row_81 i4
  · exact row_82 i4
  · exact row_83 i4
  · exact row_84 i4
  · exact row_85 i4
  · exact row_86 i4
  · exact row_87 i4
  · exact row_88 i4
  · exact row_89 i4
  · exact row_90 i4
  · exact row_91 i4
  · exact row_92 i4
  · exact row_93 i4
  · exact row_94 i4
  · exact row_95 i4
  · exact row_96 i4
  · exact row_97 i4
  · exact row_98 i4
  · exact row_99 i4
  · exact row_100 i4
  · exact row_101 i4
  · exact row_102 i4
  · exact row_103 i4
  · exact row_104 i4
  · exact row_105 i4
  · exact row_106 i4
  · exact row_107 i4
  · exact row_108 i4
  · exact row_109 i4
  · exact row_110 i4
  · exact row_111 i4
  · exact row_112 i4
  · exact row_113 i4
  · exact row_114 i4
  · exact row_115 i4
  · exact row_116 i4
  · exact row_117 i4
  · exact row_118 i4
  · exact row_119 i4
theorem all_checks (k:Fin 5→ℕ)(hk:∀ j,k j≤caps j):check k:=by
  let i0:Fin 15:=⟨k 0,by have H:=hk 0;change k 0≤14 at H;omega⟩
  let i1:Fin 2:=⟨k 1,by have H:=hk 1;change k 1≤1 at H;omega⟩
  let i2:Fin 2:=⟨k 2,by have H:=hk 2;change k 2≤1 at H;omega⟩
  let i3:Fin 2:=⟨k 3,by have H:=hk 3;change k 3≤1 at H;omega⟩
  let i4:Fin 38:=⟨k 4,by have H:=hk 4;change k 4≤37 at H;omega⟩
  have E:k=![i0.val, i1.val, i2.val, i3.val, i4.val]:=by
    funext j;fin_cases j <;> rfl
  rw [E]
  exact tuple_checks i0 i1 i2 i3 i4
#print axioms all_checks
end
end MultiAffine54
end StrongAverage
end HeterogeneousSure
end OrderValue
