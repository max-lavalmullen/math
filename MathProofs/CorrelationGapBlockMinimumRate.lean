import MathProofs.CorrelationGapBlockMinimumGrid
namespace MathProofs.CorrelationGapBlockGridReduction
open Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 0
def loss0 (m:ℝ):ℝ:=1/27-(m^3*(9*m - 5)/(9*m + 3))/(3*m+0)^3
theorem residue_rate0 (m:ℝ)(hm:2≤ m):0≤ 8/81-(3*m+0)*loss0 m ∧
    8/81-(3*m+0)*loss0 m≤ 32/(243*(3*m+0)):=by
  have H1:0< 2*m-1:=by linarith
  have H2:0< 2*m+1:=by linarith
  have H3:0< 3*m-1:=by linarith
  have H4:0< 3*m+1:=by linarith
  have H5:0< 9*m+4:=by linarith
  have H6:0< 9*m+3:=by linarith
  have H7:0< 18*m+9:=by linarith
  have HL:0< 3*m+0:=by linarith
  let u:=m-2
  have hu:0≤ u:=by dsimp [u];linarith
  have E:8/81-(3*m+0)*loss0 m=8/(81*(3*m + 1)):=by unfold loss0;field_simp [HL.ne',H1.ne',H2.ne',H3.ne',H4.ne',H5.ne',H6.ne',H7.ne'];ring
  have F:32/243-(3*m+0)*(8/81-(3*m+0)*loss0 m)=8*(3*m + 4)/(243*(3*m + 1)):=by rw [E];field_simp [HL.ne',H1.ne',H2.ne',H3.ne',H4.ne',H5.ne',H6.ne',H7.ne'];ring
  have Anum:0≤(8:ℝ):=by
    have T:(8:ℝ)=8:=by dsimp [u] <;> ring
    rw [T];positivity
  have Aden:0<(81*(3*m + 1):ℝ):=by
    have T:(81*(3*m + 1):ℝ)=243*u + 567:=by dsimp [u] <;> ring
    rw [T];positivity
  have A:0≤ 8/(81*(3*m + 1)):=by
    have EE:8/(81*(3*m + 1))=(8)/(81*(3*m + 1)):=by ring
    rw [EE];exact div_nonneg Anum Aden.le
  have Bnum:0≤(8*(3*m + 4):ℝ):=by
    have T:(8*(3*m + 4):ℝ)=24*u + 80:=by dsimp [u] <;> ring
    rw [T];positivity
  have Bden:0<(243*(3*m + 1):ℝ):=by
    have T:(243*(3*m + 1):ℝ)=729*u + 1701:=by dsimp [u] <;> ring
    rw [T];positivity
  have B:0≤ 8*(3*m + 4)/(243*(3*m + 1)):=by
    have EE:8*(3*m + 4)/(243*(3*m + 1))=(8*(3*m + 4))/(243*(3*m + 1)):=by ring
    rw [EE];exact div_nonneg Bnum Bden.le
  constructor
  · rw [E];exact A
  · have H:0≤ 32/243-(3*m+0)*(8/81-(3*m+0)*loss0 m):=F.symm ▸ B
    apply (le_div_iff₀ (by positivity:0< 243*(3*m+0))).mpr
    nlinarith only [H]
def loss1 (m:ℝ):ℝ:=1/27-(m^2*(3*m + 1)*(18*m^2 - m - 3)/((3*m - 1)*(18*m + 9)))/(3*m+1)^3
theorem residue_rate1 (m:ℝ)(hm:2≤ m):0≤ 8/81-(3*m+1)*loss1 m ∧
    8/81-(3*m+1)*loss1 m≤ 32/(243*(3*m+1)):=by
  have H1:0< 2*m-1:=by linarith
  have H2:0< 2*m+1:=by linarith
  have H3:0< 3*m-1:=by linarith
  have H4:0< 3*m+1:=by linarith
  have H5:0< 9*m+4:=by linarith
  have H6:0< 9*m+3:=by linarith
  have H7:0< 18*m+9:=by linarith
  have HL:0< 3*m+1:=by linarith
  let u:=m-2
  have hu:0≤ u:=by dsimp [u];linarith
  have E:8/81-(3*m+1)*loss1 m=(36*m^2 - m - 5)/(81*(2*m + 1)*(3*m - 1)*(3*m + 1)):=by unfold loss1;field_simp [HL.ne',H1.ne',H2.ne',H3.ne',H4.ne',H5.ne',H6.ne',H7.ne'];ring
  have F:32/243-(3*m+1)*(8/81-(3*m+1)*loss1 m)=(84*m^2 + 35*m - 17)/(243*(2*m + 1)*(3*m - 1)):=by rw [E];field_simp [HL.ne',H1.ne',H2.ne',H3.ne',H4.ne',H5.ne',H6.ne',H7.ne'];ring
  have Anum:0≤(36*m^2 - m - 5:ℝ):=by
    have T:(36*m^2 - m - 5:ℝ)=36*u^2 + 143*u + 137:=by dsimp [u] <;> ring
    rw [T];positivity
  have Aden:0<(81*(2*m + 1)*(3*m - 1)*(3*m + 1):ℝ):=by
    have T:(81*(2*m + 1)*(3*m - 1)*(3*m + 1):ℝ)=1458*u^3 + 9477*u^2 + 20250*u + 14175:=by dsimp [u] <;> ring
    rw [T];positivity
  have A:0≤(36*m^2 - m - 5)/(81*(2*m + 1)*(3*m - 1)*(3*m + 1)):=by
    have EE:(36*m^2 - m - 5)/(81*(2*m + 1)*(3*m - 1)*(3*m + 1))=(36*m^2 - m - 5)/(81*(2*m + 1)*(3*m - 1)*(3*m + 1)):=by ring
    rw [EE];exact div_nonneg Anum Aden.le
  have Bnum:0≤(84*m^2 + 35*m - 17:ℝ):=by
    have T:(84*m^2 + 35*m - 17:ℝ)=84*u^2 + 371*u + 389:=by dsimp [u] <;> ring
    rw [T];positivity
  have Bden:0<(243*(2*m + 1)*(3*m - 1):ℝ):=by
    have T:(243*(2*m + 1)*(3*m - 1):ℝ)=1458*u^2 + 6075*u + 6075:=by dsimp [u] <;> ring
    rw [T];positivity
  have B:0≤(84*m^2 + 35*m - 17)/(243*(2*m + 1)*(3*m - 1)):=by
    have EE:(84*m^2 + 35*m - 17)/(243*(2*m + 1)*(3*m - 1))=(84*m^2 + 35*m - 17)/(243*(2*m + 1)*(3*m - 1)):=by ring
    rw [EE];exact div_nonneg Bnum Bden.le
  constructor
  · rw [E];exact A
  · have H:0≤ 32/243-(3*m+1)*(8/81-(3*m+1)*loss1 m):=F.symm ▸ B
    apply (le_div_iff₀ (by positivity:0< 243*(3*m+1))).mpr
    nlinarith only [H]
def loss2 (m:ℝ):ℝ:=1/27-(m*(3*m + 2)*(9*m^2 + 8*m + 4)/(27*m + 12))/(3*m+2)^3
theorem residue_rate2 (m:ℝ)(hm:2≤ m):0≤ 8/81-(3*m+2)*loss2 m ∧
    8/81-(3*m+2)*loss2 m≤ 32/(243*(3*m+2)):=by
  have H1:0< 2*m-1:=by linarith
  have H2:0< 2*m+1:=by linarith
  have H3:0< 3*m-1:=by linarith
  have H4:0< 3*m+1:=by linarith
  have H5:0< 9*m+4:=by linarith
  have H6:0< 9*m+3:=by linarith
  have H7:0< 18*m+9:=by linarith
  have HL:0< 3*m+2:=by linarith
  let u:=m-2
  have hu:0≤ u:=by dsimp [u];linarith
  have E:8/81-(3*m+2)*loss2 m=16*(6*m + 1)/(81*(3*m + 2)*(9*m + 4)):=by unfold loss2;field_simp [HL.ne',H1.ne',H2.ne',H3.ne',H4.ne',H5.ne',H6.ne',H7.ne'];ring
  have F:32/243-(3*m+2)*(8/81-(3*m+2)*loss2 m)=80/(243*(9*m + 4)):=by rw [E];field_simp [HL.ne',H1.ne',H2.ne',H3.ne',H4.ne',H5.ne',H6.ne',H7.ne'];ring
  have Anum:0≤(16*(6*m + 1):ℝ):=by
    have T:(16*(6*m + 1):ℝ)=96*u + 208:=by dsimp [u] <;> ring
    rw [T];positivity
  have Aden:0<(81*(3*m + 2)*(9*m + 4):ℝ):=by
    have T:(81*(3*m + 2)*(9*m + 4):ℝ)=2187*u^2 + 11178*u + 14256:=by dsimp [u] <;> ring
    rw [T];positivity
  have A:0≤ 16*(6*m + 1)/(81*(3*m + 2)*(9*m + 4)):=by
    have EE:16*(6*m + 1)/(81*(3*m + 2)*(9*m + 4))=(16*(6*m + 1))/(81*(3*m + 2)*(9*m + 4)):=by ring
    rw [EE];exact div_nonneg Anum Aden.le
  have Bnum:0≤(80:ℝ):=by
    have T:(80:ℝ)=80:=by dsimp [u] <;> ring
    rw [T];positivity
  have Bden:0<(243*(9*m + 4):ℝ):=by
    have T:(243*(9*m + 4):ℝ)=2187*u + 5346:=by dsimp [u] <;> ring
    rw [T];positivity
  have B:0≤ 80/(243*(9*m + 4)):=by
    have EE:80/(243*(9*m + 4))=(80)/(243*(9*m + 4)):=by ring
    rw [EE];exact div_nonneg Bnum Bden.le
  constructor
  · rw [E];exact A
  · have H:0≤ 32/243-(3*m+2)*(8/81-(3*m+2)*loss2 m):=F.symm ▸ B
    apply (le_div_iff₀ (by positivity:0< 243*(3*m+2))).mpr
    nlinarith only [H]
/-- The second-order uniform bound cannot be decreased, along residue two. -/
theorem residue2_second_order (m:ℝ)(hm:2≤ m):
    (3*m+2)*(8/81-(3*m+2)*loss2 m)=32/243-80/(243*(9*m+4)):=by
  have H1:0<3*m+2:=by linarith
  have H2:0<9*m+4:=by linarith
  have H3:0<27*m+12:=by linarith
  unfold loss2
  field_simp [H1.ne',H2.ne',H3.ne']
  ring
#print axioms residue_rate0
#print axioms residue_rate1
#print axioms residue_rate2
#print axioms residue2_second_order
end
end MathProofs.CorrelationGapBlockGridReduction
