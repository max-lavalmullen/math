import MathProofs.OrderValueSharpGlobal.Core.CenteredLaw
import MathProofs.OrderValueSharpGlobal.Core.ReparamFormula
import MathProofs.OrderValueSharpGlobal.Core.ReversePacket
import MathProofs.OrderValueSharpGlobal.Core.Constant
import MathProofs.OrderValueScale

namespace SharpIntervals
open OrderValue
noncomputable section

/-- A verified centered leaf proves the sharp candidate lower bound for
every represented finite triple, without fixed signs of its cap gaps. -/
theorem reverseCheck_rational_bare {n m l : ℕ} (X : Law n) (Y : Law m) (Z : Law l)
    {C : SixBox} {b ka kx ky kz kp : ℝ}
    (hb : Inside C.b b) (hka : Inside C.ka ka) (hkx : Inside C.kx kx)
    (hky : Inside C.ky ky) (hkz : Inside C.kz kz) (hkp : Inside C.kp kp)
    (a0 : 0≤b*ka)
    (hX : mu X=b*ka) (hY : mu Y=b) (hZ : mu Z=1)
    (hx : cap X b=b*ka*kx) (hy : cap Y (b*ka)=b*ka*ky)
    (hz : cap Z (b*ka)=b*ka*kz)
    (hp : cap X 1=b*ka*kx+min (min (b*ka*(1-kx)) (1-b)) (ka*kx*(1-b))*kp)
    (ok : reverseCheck C = true) :
    12*(R3 X Y Z-H3 X Y Z)-((1769950275:ℝ)/10000000000)*(3*H3 X Y Z)≤0 := by
  let k : ℝ := 1769950275/10000000000
  have K : 0≤k := by norm_num [k]
  have G₀ := reparamRealGuards_eq_center b ka kx ky kz kp k
    (reverseCheck_guards hb hka hkx hky hkz hkp ok)
  have G := (centerRealGuards_eq b ka kx ky kz kp k).mp G₀
  have F : centerDualReal b ka kx ky kz kp k≤0 := by
    rw [←reparamDualReal_eq_center b ka kx ky kz kp k G.1]
    exact reverseCheck_sound hb hka hkx hky hkz hkp ok
  obtain ⟨hb1,ha1,hab,t2,t3⟩ := G
  rw [←hp,←hz] at t2
  rw [←hx,←hy] at t3
  have A := abs_dual_actual X Y Z hX hY hZ a0 (sub_pos.mp hab) (sub_pos.mp hb1) K t2 t3
  rw [centerDualReal_eq] at F
  rw [←hp,←hx,←hy,←hz] at F
  rw [abs_sub_comm (cap Z (b*ka)) (cap X 1),
    abs_sub_comm (cap Y (b*ka)) (cap X b)] at F
  exact A.trans F

#print axioms reverseCheck_rational_bare
end
end SharpIntervals
