import MathProofs.OrderValueActiveSecondOrder.ThirdOrderBasicRates
namespace OrderValue
namespace HeterogeneousSure
open Filter Topology
noncomputable section
set_option maxHeartbeats 1500000

theorem midpoint_admissible (m t:ℕ)(hm:8 ≤ m)(ht:(t:ℝ) ≤ (m:ℝ)/8):
    ∃ r:ℕ,t<r ∧ r ≤ m ∧ (m:ℝ)/2 ≤ (m:ℝ)-(r:ℝ) ∧
      (m:ℝ)-(r:ℝ) ≤ 4*((r:ℝ)-(t:ℝ)):=by
  let r:=m/2
  have E:2*r ≤ m:=by dsimp [r];omega
  have F:m ≤ 2*r+1:=by dsimp [r];omega
  have E0:2*(r:ℝ) ≤ (m:ℝ):=by exact_mod_cast E
  have F0:(m:ℝ) ≤ 2*(r:ℝ)+1:=by exact_mod_cast F
  have H0:8 ≤ (m:ℝ):=by exact_mod_cast hm
  have T:(t:ℝ)<(r:ℝ):=by linarith only [ht,F0,H0]
  exact ⟨r,by exact_mod_cast T,by omega,by linarith only [E0],by linarith only [F0,ht,H0]⟩

theorem eventual_midpoint (m:ℕ → ℕ)(w z:ℕ → ℝ)(t:ℕ → ℕ)(b:ℝ)
    (hw:Tendsto w atTop atTop)(hm:∀ᶠ n in atTop,w n^2=z n ∧ z n^2=(m n:ℝ))
    (ht:Tendsto (fun n=>(t n:ℝ)/z n) atTop (𝓝 b)):
    ∀ᶠ n in atTop,∃ r:ℕ,t n<r ∧ r ≤ m n ∧ (m n:ℝ)/2 ≤ (m n:ℝ)-(r:ℝ) ∧
      (m n:ℝ)-(r:ℝ) ≤ 4*((r:ℝ)-(t n:ℝ)):=by
  have W:Tendsto (fun n=>(w n)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp hw
  have Z:Tendsto (fun n=>(z n)⁻¹) atTop (𝓝 0):=by
    apply (show Tendsto (fun n=>(w n)⁻¹^2) atTop (𝓝 0) by simpa using W.pow 2).congr'
    filter_upwards [hm] with n H;rw [←H.1];ring
  have T:Tendsto (fun n=>(t n:ℝ)/(m n:ℝ)) atTop (𝓝 0):=by
    apply (show Tendsto (fun n=>(t n:ℝ)/z n*(z n)⁻¹) atTop (𝓝 0) by simpa using ht.mul Z).congr'
    filter_upwards [hm] with n H;rw [←H.2];ring
  filter_upwards [T.eventually_lt_const (show (0:ℝ)<1/8 by norm_num),hm,hw.eventually (eventually_gt_atTop (2:ℝ))] with n I H Wn
  have M:w n^4=(m n:ℝ):=by rw [←H.2,←H.1];ring
  have mp:8 ≤ (m n:ℝ):=by rw [←M];nlinarith only [pow_le_pow_left₀ (show 0 ≤ (2:ℝ) by norm_num) Wn.le 4]
  have J:(t n:ℝ) ≤ (m n:ℝ)/8:=by
    have H0:=(div_lt_iff₀ (by linarith : 0<(m n:ℝ))).mp I
    linarith
  exact midpoint_admissible (m n) (t n) (by exact_mod_cast mp) J

#print axioms midpoint_admissible
#print axioms eventual_midpoint
end
end HeterogeneousSure
end OrderValue
