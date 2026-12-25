import MathProofs.OrderValueStrongAverage.MultiAffine51Rows00
import MathProofs.OrderValueStrongAverage.MultiAffine51Rows01
import MathProofs.OrderValueStrongAverage.MultiAffine51Rows02
import MathProofs.OrderValueStrongAverage.MultiAffine51Rows03
import MathProofs.OrderValueStrongAverage.MultiAffine51Rows04
import MathProofs.OrderValueStrongAverage.MultiAffine51Rows05
import MathProofs.OrderValueStrongAverage.MultiAffine51Rows06
import MathProofs.OrderValueStrongAverage.MultiAffine51Rows07
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
namespace MultiAffine51
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem tuple_checks (i0:Fin 15)(i1:Fin 2)(i2:Fin 37):check ![i0.val, i1.val, i2.val]:=by
  fin_cases i0
  all_goals fin_cases i1
  · exact row_0 i2
  · exact row_1 i2
  · exact row_2 i2
  · exact row_3 i2
  · exact row_4 i2
  · exact row_5 i2
  · exact row_6 i2
  · exact row_7 i2
  · exact row_8 i2
  · exact row_9 i2
  · exact row_10 i2
  · exact row_11 i2
  · exact row_12 i2
  · exact row_13 i2
  · exact row_14 i2
  · exact row_15 i2
  · exact row_16 i2
  · exact row_17 i2
  · exact row_18 i2
  · exact row_19 i2
  · exact row_20 i2
  · exact row_21 i2
  · exact row_22 i2
  · exact row_23 i2
  · exact row_24 i2
  · exact row_25 i2
  · exact row_26 i2
  · exact row_27 i2
  · exact row_28 i2
  · exact row_29 i2
theorem all_checks (k:Fin 3→ℕ)(hk:∀ j,k j≤caps j):check k:=by
  let i0:Fin 15:=⟨k 0,by have H:=hk 0;change k 0≤14 at H;omega⟩
  let i1:Fin 2:=⟨k 1,by have H:=hk 1;change k 1≤1 at H;omega⟩
  let i2:Fin 37:=⟨k 2,by have H:=hk 2;change k 2≤36 at H;omega⟩
  have E:k=![i0.val, i1.val, i2.val]:=by
    funext j;fin_cases j <;> rfl
  rw [E]
  exact tuple_checks i0 i1 i2
#print axioms all_checks
end
end MultiAffine51
end StrongAverage
end HeterogeneousSure
end OrderValue
