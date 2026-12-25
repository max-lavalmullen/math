import MathProofs.OrderValueStrongAverage.MultiAffine55Rows00
import MathProofs.OrderValueStrongAverage.MultiAffine55Rows01
import MathProofs.OrderValueStrongAverage.MultiAffine55Rows02
import MathProofs.OrderValueStrongAverage.MultiAffine55Rows03
import MathProofs.OrderValueStrongAverage.MultiAffine55Rows04
import MathProofs.OrderValueStrongAverage.MultiAffine55Rows05
import MathProofs.OrderValueStrongAverage.MultiAffine55Rows06
import MathProofs.OrderValueStrongAverage.MultiAffine55Rows07
import MathProofs.OrderValueStrongAverage.MultiAffine55Rows08
import MathProofs.OrderValueStrongAverage.MultiAffine55Rows09
import MathProofs.OrderValueStrongAverage.MultiAffine55Rows10
import MathProofs.OrderValueStrongAverage.MultiAffine55Rows11
import MathProofs.OrderValueStrongAverage.MultiAffine55Rows12
import MathProofs.OrderValueStrongAverage.MultiAffine55Rows13
import MathProofs.OrderValueStrongAverage.MultiAffine55Rows14
import MathProofs.OrderValueStrongAverage.MultiAffine55Rows15
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
namespace MultiAffine55
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem tuple_checks (i0:Fin 16)(i1:Fin 2)(i2:Fin 2)(i3:Fin 39):check ![i0.val, i1.val, i2.val, i3.val]:=by
  fin_cases i0
  all_goals fin_cases i1
  all_goals fin_cases i2
  · exact row_0 i3
  · exact row_1 i3
  · exact row_2 i3
  · exact row_3 i3
  · exact row_4 i3
  · exact row_5 i3
  · exact row_6 i3
  · exact row_7 i3
  · exact row_8 i3
  · exact row_9 i3
  · exact row_10 i3
  · exact row_11 i3
  · exact row_12 i3
  · exact row_13 i3
  · exact row_14 i3
  · exact row_15 i3
  · exact row_16 i3
  · exact row_17 i3
  · exact row_18 i3
  · exact row_19 i3
  · exact row_20 i3
  · exact row_21 i3
  · exact row_22 i3
  · exact row_23 i3
  · exact row_24 i3
  · exact row_25 i3
  · exact row_26 i3
  · exact row_27 i3
  · exact row_28 i3
  · exact row_29 i3
  · exact row_30 i3
  · exact row_31 i3
  · exact row_32 i3
  · exact row_33 i3
  · exact row_34 i3
  · exact row_35 i3
  · exact row_36 i3
  · exact row_37 i3
  · exact row_38 i3
  · exact row_39 i3
  · exact row_40 i3
  · exact row_41 i3
  · exact row_42 i3
  · exact row_43 i3
  · exact row_44 i3
  · exact row_45 i3
  · exact row_46 i3
  · exact row_47 i3
  · exact row_48 i3
  · exact row_49 i3
  · exact row_50 i3
  · exact row_51 i3
  · exact row_52 i3
  · exact row_53 i3
  · exact row_54 i3
  · exact row_55 i3
  · exact row_56 i3
  · exact row_57 i3
  · exact row_58 i3
  · exact row_59 i3
  · exact row_60 i3
  · exact row_61 i3
  · exact row_62 i3
  · exact row_63 i3
theorem all_checks (k:Fin 4→ℕ)(hk:∀ j,k j≤caps j):check k:=by
  let i0:Fin 16:=⟨k 0,by have H:=hk 0;change k 0≤15 at H;omega⟩
  let i1:Fin 2:=⟨k 1,by have H:=hk 1;change k 1≤1 at H;omega⟩
  let i2:Fin 2:=⟨k 2,by have H:=hk 2;change k 2≤1 at H;omega⟩
  let i3:Fin 39:=⟨k 3,by have H:=hk 3;change k 3≤38 at H;omega⟩
  have E:k=![i0.val, i1.val, i2.val, i3.val]:=by
    funext j;fin_cases j <;> rfl
  rw [E]
  exact tuple_checks i0 i1 i2 i3
#print axioms all_checks
end
end MultiAffine55
end StrongAverage
end HeterogeneousSure
end OrderValue
