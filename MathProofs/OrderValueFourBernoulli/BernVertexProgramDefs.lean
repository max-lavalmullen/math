import MathProofs.OrderValueFourBernoulli.BernVertexBound
import MathProofs.OrderValueFourBernoulli.EqualFourWitness
namespace OrderValue
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

def bernH01 : BernExpr := (.stage 0 0 .zero)
def bernH02 : BernExpr := (.stage 1 1 .zero)
def bernH03 : BernExpr := .divN (.add (.stage 0 2 bernH02) (.stage 1 3 bernH01)) 1
def bernH04 : BernExpr := (.stage 2 4 .zero)
def bernH05 : BernExpr := .divN (.add (.stage 0 5 bernH04) (.stage 2 6 bernH01)) 1
def bernH06 : BernExpr := .divN (.add (.stage 1 7 bernH04) (.stage 2 8 bernH02)) 1
def bernH07 : BernExpr := .divN (.add (.add (.stage 0 9 bernH06) (.stage 1 10 bernH05)) (.stage 2 11 bernH03)) 2
def bernH08 : BernExpr := (.stage 3 12 .zero)
def bernH09 : BernExpr := .divN (.add (.stage 0 13 bernH08) (.stage 3 14 bernH01)) 1
def bernH10 : BernExpr := .divN (.add (.stage 1 15 bernH08) (.stage 3 16 bernH02)) 1
def bernH11 : BernExpr := .divN (.add (.add (.stage 0 17 bernH10) (.stage 1 18 bernH09)) (.stage 3 19 bernH03)) 2
def bernH12 : BernExpr := .divN (.add (.stage 2 20 bernH08) (.stage 3 21 bernH04)) 1
def bernH13 : BernExpr := .divN (.add (.add (.stage 0 22 bernH12) (.stage 2 23 bernH09)) (.stage 3 24 bernH05)) 2
def bernH14 : BernExpr := .divN (.add (.add (.stage 1 25 bernH12) (.stage 2 26 bernH10)) (.stage 3 27 bernH06)) 2
def bernH15 : BernExpr := .divN (.add (.add (.add (.stage 0 28 bernH14) (.stage 1 29 bernH13)) (.stage 2 30 bernH11)) (.stage 3 31 bernH07)) 3

def bernHExpr : BernExpr := bernH15
def bernRExpr : BernExpr := .divN (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.stage 0 0 (.stage 1 0 (.stage 2 0 (.stage 3 0 .zero)))) (.stage 0 0 (.stage 1 0 (.stage 3 0 (.stage 2 0 .zero))))) (.stage 0 0 (.stage 2 0 (.stage 1 0 (.stage 3 0 .zero))))) (.stage 0 0 (.stage 2 0 (.stage 3 0 (.stage 1 0 .zero))))) (.stage 0 0 (.stage 3 0 (.stage 1 0 (.stage 2 0 .zero))))) (.stage 0 0 (.stage 3 0 (.stage 2 0 (.stage 1 0 .zero))))) (.stage 1 0 (.stage 0 0 (.stage 2 0 (.stage 3 0 .zero))))) (.stage 1 0 (.stage 0 0 (.stage 3 0 (.stage 2 0 .zero))))) (.stage 1 0 (.stage 2 0 (.stage 0 0 (.stage 3 0 .zero))))) (.stage 1 0 (.stage 2 0 (.stage 3 0 (.stage 0 0 .zero))))) (.stage 1 0 (.stage 3 0 (.stage 0 0 (.stage 2 0 .zero))))) (.stage 1 0 (.stage 3 0 (.stage 2 0 (.stage 0 0 .zero))))) (.stage 2 0 (.stage 0 0 (.stage 1 0 (.stage 3 0 .zero))))) (.stage 2 0 (.stage 0 0 (.stage 3 0 (.stage 1 0 .zero))))) (.stage 2 0 (.stage 1 0 (.stage 0 0 (.stage 3 0 .zero))))) (.stage 2 0 (.stage 1 0 (.stage 3 0 (.stage 0 0 .zero))))) (.stage 2 0 (.stage 3 0 (.stage 0 0 (.stage 1 0 .zero))))) (.stage 2 0 (.stage 3 0 (.stage 1 0 (.stage 0 0 .zero))))) (.stage 3 0 (.stage 0 0 (.stage 1 0 (.stage 2 0 .zero))))) (.stage 3 0 (.stage 0 0 (.stage 2 0 (.stage 1 0 .zero))))) (.stage 3 0 (.stage 1 0 (.stage 0 0 (.stage 2 0 .zero))))) (.stage 3 0 (.stage 1 0 (.stage 2 0 (.stage 0 0 .zero))))) (.stage 3 0 (.stage 2 0 (.stage 0 0 (.stage 1 0 .zero))))) (.stage 3 0 (.stage 2 0 (.stage 1 0 (.stage 0 0 .zero))))) 23
theorem bernH_valid : bernHExpr.valid=true := by decide +kernel
theorem bernR_valid : bernRExpr.valid=true := by decide +kernel

def bernMap (v : Fin 4→ℝ) (i : Fin 4) (t : ℝ) : ℝ := bernStageChoice (v i) t none

#print axioms bernH_valid
#print axioms bernR_valid
end
end OrderValue
