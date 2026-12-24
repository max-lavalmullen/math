import MathProofs.OrderValueFourOfferCompression
namespace OrderValue
noncomputable section
set_option maxHeartbeats 6000000

def dirLow (s:ℝ):ℝ:=(((24:ℝ)/7)+((-2:ℝ)/7)*s)
def dirHigh (s:ℝ):ℝ:=(((19:ℝ)/7)+((-1:ℝ)/7)*s)
def dirQ (s:ℝ):ℝ:=(((23:ℝ)/11)+((-2:ℝ)/11)*s)
def dirA (s t:ℝ):ℝ:=dirLow s+t
def dirB (s t:ℝ):ℝ:=(1-dirQ s)*max (dirLow s) t+dirQ s*max (dirHigh s) t
def dirC (t:ℝ):ℝ:=max 1 t
def dirD (u:ℝ→ℝ)(t:ℝ):ℝ:=t+u t

end
end OrderValue
