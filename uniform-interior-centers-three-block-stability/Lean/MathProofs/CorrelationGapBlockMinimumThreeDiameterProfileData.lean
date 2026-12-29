import Mathlib.Data.Real.Basic
import Mathlib.Tactic
namespace MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.DiameterGrid.DiameterProfile
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def H(g:ℝ):ℝ:=
  if g ≤ (1/9:ℝ) then (9/2:ℝ)*g+(0:ℝ) else
  if g ≤ (1/8:ℝ) then (0:ℝ)*g+(1/2:ℝ) else
  if g ≤ (1/6:ℝ) then (4:ℝ)*g+(0:ℝ) else
  if g ≤ (4/15:ℝ) then (0:ℝ)*g+(2/3:ℝ) else
  if g ≤ (7/15:ℝ) then (5/3:ℝ)*g+(2/9:ℝ) else
  if g ≤ (202/177:ℝ) then (0:ℝ)*g+(1:ℝ) else
  if g ≤ (38/27:ℝ) then (-59/53:ℝ)*g+(361/159:ℝ) else
  if g ≤ (37/26:ℝ) then (-26/11:ℝ)*g+(133/33:ℝ) else
  (0:ℝ)*g+(2/3:ℝ)
def D(g:ℝ):ℝ:=
  if g=(0:ℝ) then (2/3:ℝ) else
  if g=(1/9:ℝ) then (0:ℝ) else
  if g=(1/8:ℝ) then (15/28:ℝ) else
  if g=(1/6:ℝ) then (0:ℝ) else
  if g=(4/15:ℝ) then (11/45:ℝ) else
  if g=(7/15:ℝ) then (0:ℝ) else
  if g=(202/177:ℝ) then (0:ℝ) else
  if g=(38/27:ℝ) then (0:ℝ) else
  if g=(37/26:ℝ) then (70/117:ℝ) else
  if g=(32/21:ℝ) then (0:ℝ) else
  if g ≤ (1/9:ℝ) then (-6:ℝ)*g+(2/3:ℝ) else
  if g ≤ (1/8:ℝ) then (15:ℝ)*g+(-5/3:ℝ) else
  if g ≤ (2/15:ℝ) then (-4:ℝ)*g+(11/12:ℝ) else
  if g ≤ (1/6:ℝ) then (-23/2:ℝ)*g+(23/12:ℝ) else
  if g ≤ (4/15:ℝ) then (22/9:ℝ)*g+(-11/27:ℝ) else
  if g ≤ (7/15:ℝ) then (0:ℝ)*g+(0:ℝ) else
  if g ≤ (2/3:ℝ) then (15/4:ℝ)*g+(-7/4:ℝ) else
  if g ≤ (7/9:ℝ) then (-13/18:ℝ)*g+(133/108:ℝ) else
  if g ≤ (482/615:ℝ) then (-251/198:ℝ)*g+(1967/1188:ℝ) else
  if g ≤ (154/159:ℝ) then (-3/4:ℝ)*g+(5/4:ℝ) else
  if g ≤ (23/21:ℝ) then (-293/108:ℝ)*g+(1021/324:ℝ) else
  if g ≤ (202/177:ℝ) then (-2006/513:ℝ)*g+(6868/1539:ℝ) else
  if g ≤ (38/27:ℝ) then (0:ℝ)*g+(0:ℝ) else
  if g ≤ (37/26:ℝ) then (0:ℝ)*g+(0:ℝ) else
  (-196/33:ℝ)*g+(896/99:ℝ)
theorem hE0:H (0:ℝ)=(0:ℝ):=by norm_num [H]
theorem dE0:D (0:ℝ)=(2/3:ℝ):=by norm_num [D]
theorem hE1:H (1/9:ℝ)=(1/2:ℝ):=by norm_num [H]
theorem dE1:D (1/9:ℝ)=(0:ℝ):=by norm_num [D]
theorem hE2:H (1/8:ℝ)=(1/2:ℝ):=by norm_num [H]
theorem dE2:D (1/8:ℝ)=(15/28:ℝ):=by norm_num [D]
theorem hE3:H (1/6:ℝ)=(2/3:ℝ):=by norm_num [H]
theorem dE3:D (1/6:ℝ)=(0:ℝ):=by norm_num [D]
theorem hE4:H (4/15:ℝ)=(2/3:ℝ):=by norm_num [H]
theorem dE4:D (4/15:ℝ)=(11/45:ℝ):=by norm_num [D]
theorem hE5:H (7/15:ℝ)=(1:ℝ):=by norm_num [H]
theorem dE5:D (7/15:ℝ)=(0:ℝ):=by norm_num [D]
theorem hE6:H (202/177:ℝ)=(1:ℝ):=by norm_num [H]
theorem dE6:D (202/177:ℝ)=(0:ℝ):=by norm_num [D]
theorem hE7:H (38/27:ℝ)=(19/27:ℝ):=by norm_num [H]
theorem dE7:D (38/27:ℝ)=(0:ℝ):=by norm_num [D]
theorem hE8:H (37/26:ℝ)=(2/3:ℝ):=by norm_num [H]
theorem dE8:D (37/26:ℝ)=(70/117:ℝ):=by norm_num [D]
theorem hE9:H (32/21:ℝ)=(2/3:ℝ):=by norm_num [H]
theorem dE9:D (32/21:ℝ)=(0:ℝ):=by norm_num [D]
theorem h0(g:ℝ)(a:(0:ℝ)<g)(b:g<(1/9:ℝ)):H g=(9/2:ℝ)*g+(0:ℝ):=by
  unfold H
  rw [if_pos b.le]
theorem h1(g:ℝ)(a:(1/9:ℝ)<g)(b:g<(1/8:ℝ)):H g=(0:ℝ)*g+(1/2:ℝ):=by
  unfold H
  rw [if_neg (show ¬g ≤ (1/9:ℝ) by linarith)]
  rw [if_pos b.le]
theorem h2(g:ℝ)(a:(1/8:ℝ)<g)(b:g<(1/6:ℝ)):H g=(4:ℝ)*g+(0:ℝ):=by
  unfold H
  rw [if_neg (show ¬g ≤ (1/9:ℝ) by linarith)]
  rw [if_neg (show ¬g ≤ (1/8:ℝ) by linarith)]
  rw [if_pos b.le]
theorem h3(g:ℝ)(a:(1/6:ℝ)<g)(b:g<(4/15:ℝ)):H g=(0:ℝ)*g+(2/3:ℝ):=by
  unfold H
  rw [if_neg (show ¬g ≤ (1/9:ℝ) by linarith)]
  rw [if_neg (show ¬g ≤ (1/8:ℝ) by linarith)]
  rw [if_neg (show ¬g ≤ (1/6:ℝ) by linarith)]
  rw [if_pos b.le]
theorem h4(g:ℝ)(a:(4/15:ℝ)<g)(b:g<(7/15:ℝ)):H g=(5/3:ℝ)*g+(2/9:ℝ):=by
  unfold H
  rw [if_neg (show ¬g ≤ (1/9:ℝ) by linarith)]
  rw [if_neg (show ¬g ≤ (1/8:ℝ) by linarith)]
  rw [if_neg (show ¬g ≤ (1/6:ℝ) by linarith)]
  rw [if_neg (show ¬g ≤ (4/15:ℝ) by linarith)]
  rw [if_pos b.le]
theorem h5(g:ℝ)(a:(7/15:ℝ)<g)(b:g<(202/177:ℝ)):H g=(0:ℝ)*g+(1:ℝ):=by
  unfold H
  rw [if_neg (show ¬g ≤ (1/9:ℝ) by linarith)]
  rw [if_neg (show ¬g ≤ (1/8:ℝ) by linarith)]
  rw [if_neg (show ¬g ≤ (1/6:ℝ) by linarith)]
  rw [if_neg (show ¬g ≤ (4/15:ℝ) by linarith)]
  rw [if_neg (show ¬g ≤ (7/15:ℝ) by linarith)]
  rw [if_pos b.le]
theorem h6(g:ℝ)(a:(202/177:ℝ)<g)(b:g<(38/27:ℝ)):H g=(-59/53:ℝ)*g+(361/159:ℝ):=by
  unfold H
  rw [if_neg (show ¬g ≤ (1/9:ℝ) by linarith)]
  rw [if_neg (show ¬g ≤ (1/8:ℝ) by linarith)]
  rw [if_neg (show ¬g ≤ (1/6:ℝ) by linarith)]
  rw [if_neg (show ¬g ≤ (4/15:ℝ) by linarith)]
  rw [if_neg (show ¬g ≤ (7/15:ℝ) by linarith)]
  rw [if_neg (show ¬g ≤ (202/177:ℝ) by linarith)]
  rw [if_pos b.le]
theorem h7(g:ℝ)(a:(38/27:ℝ)<g)(b:g<(37/26:ℝ)):H g=(-26/11:ℝ)*g+(133/33:ℝ):=by
  unfold H
  rw [if_neg (show ¬g ≤ (1/9:ℝ) by linarith)]
  rw [if_neg (show ¬g ≤ (1/8:ℝ) by linarith)]
  rw [if_neg (show ¬g ≤ (1/6:ℝ) by linarith)]
  rw [if_neg (show ¬g ≤ (4/15:ℝ) by linarith)]
  rw [if_neg (show ¬g ≤ (7/15:ℝ) by linarith)]
  rw [if_neg (show ¬g ≤ (202/177:ℝ) by linarith)]
  rw [if_neg (show ¬g ≤ (38/27:ℝ) by linarith)]
  rw [if_pos b.le]
theorem h8(g:ℝ)(a:(37/26:ℝ)<g)(b:g<(32/21:ℝ)):H g=(0:ℝ)*g+(2/3:ℝ):=by
  unfold H
  rw [if_neg (show ¬g ≤ (1/9:ℝ) by linarith)]
  rw [if_neg (show ¬g ≤ (1/8:ℝ) by linarith)]
  rw [if_neg (show ¬g ≤ (1/6:ℝ) by linarith)]
  rw [if_neg (show ¬g ≤ (4/15:ℝ) by linarith)]
  rw [if_neg (show ¬g ≤ (7/15:ℝ) by linarith)]
  rw [if_neg (show ¬g ≤ (202/177:ℝ) by linarith)]
  rw [if_neg (show ¬g ≤ (38/27:ℝ) by linarith)]
  rw [if_neg (show ¬g ≤ (37/26:ℝ) by linarith)]
theorem d0(g:ℝ)(a:(0:ℝ)<g)(b:g<(1/9:ℝ))(c:(0:ℝ) ≤ g)(d:g ≤ (1/9:ℝ)):D g=(-6:ℝ)*g+(2/3:ℝ):=by
  have C:(0:ℝ)<g:=a
  unfold D
  rw [if_neg (show g≠(0:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(1/9:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(1/8:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(1/6:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(4/15:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(7/15:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(202/177:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(38/27:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(37/26:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(32/21:ℝ) by intro E;linarith)]
  rw [if_pos d]
theorem d1(g:ℝ)(a:(1/9:ℝ)<g)(b:g<(1/8:ℝ))(c:(1/9:ℝ) ≤ g)(d:g ≤ (1/8:ℝ)):D g=(15:ℝ)*g+(-5/3:ℝ):=by
  have C:(1/9:ℝ)<g:=a
  unfold D
  rw [if_neg (show g≠(0:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(1/9:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(1/8:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(1/6:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(4/15:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(7/15:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(202/177:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(38/27:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(37/26:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(32/21:ℝ) by intro E;linarith)]
  rw [if_neg (show ¬g ≤ (1/9:ℝ) by linarith)]
  rw [if_pos d]
theorem d2(g:ℝ)(a:(1/8:ℝ)<g)(b:g<(1/6:ℝ))(c:(1/8:ℝ) ≤ g)(d:g ≤ (2/15:ℝ)):D g=(-4:ℝ)*g+(11/12:ℝ):=by
  have C:(1/8:ℝ)<g:=a
  unfold D
  rw [if_neg (show g≠(0:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(1/9:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(1/8:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(1/6:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(4/15:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(7/15:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(202/177:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(38/27:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(37/26:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(32/21:ℝ) by intro E;linarith)]
  rw [if_neg (show ¬g ≤ (1/9:ℝ) by linarith)]
  rw [if_neg (show ¬g ≤ (1/8:ℝ) by linarith)]
  rw [if_pos d]
theorem d3(g:ℝ)(a:(1/8:ℝ)<g)(b:g<(1/6:ℝ))(c:(2/15:ℝ) ≤ g)(d:g ≤ (1/6:ℝ)):D g=(-23/2:ℝ)*g+(23/12:ℝ):=by
  by_cases K:g=(2/15:ℝ)
  · subst g;norm_num [D]
  have C:(2/15:ℝ)<g:=lt_of_le_of_ne c (Ne.symm K)
  unfold D
  rw [if_neg (show g≠(0:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(1/9:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(1/8:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(1/6:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(4/15:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(7/15:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(202/177:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(38/27:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(37/26:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(32/21:ℝ) by intro E;linarith)]
  rw [if_neg (show ¬g ≤ (1/9:ℝ) by linarith)]
  rw [if_neg (show ¬g ≤ (1/8:ℝ) by linarith)]
  rw [if_neg (show ¬g ≤ (2/15:ℝ) by linarith)]
  rw [if_pos d]
theorem d4(g:ℝ)(a:(1/6:ℝ)<g)(b:g<(4/15:ℝ))(c:(1/6:ℝ) ≤ g)(d:g ≤ (4/15:ℝ)):D g=(22/9:ℝ)*g+(-11/27:ℝ):=by
  have C:(1/6:ℝ)<g:=a
  unfold D
  rw [if_neg (show g≠(0:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(1/9:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(1/8:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(1/6:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(4/15:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(7/15:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(202/177:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(38/27:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(37/26:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(32/21:ℝ) by intro E;linarith)]
  rw [if_neg (show ¬g ≤ (1/9:ℝ) by linarith)]
  rw [if_neg (show ¬g ≤ (1/8:ℝ) by linarith)]
  rw [if_neg (show ¬g ≤ (2/15:ℝ) by linarith)]
  rw [if_neg (show ¬g ≤ (1/6:ℝ) by linarith)]
  rw [if_pos d]
theorem d5(g:ℝ)(a:(4/15:ℝ)<g)(b:g<(7/15:ℝ))(c:(4/15:ℝ) ≤ g)(d:g ≤ (7/15:ℝ)):D g=(0:ℝ)*g+(0:ℝ):=by
  have C:(4/15:ℝ)<g:=a
  unfold D
  rw [if_neg (show g≠(0:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(1/9:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(1/8:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(1/6:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(4/15:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(7/15:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(202/177:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(38/27:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(37/26:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(32/21:ℝ) by intro E;linarith)]
  rw [if_neg (show ¬g ≤ (1/9:ℝ) by linarith)]
  rw [if_neg (show ¬g ≤ (1/8:ℝ) by linarith)]
  rw [if_neg (show ¬g ≤ (2/15:ℝ) by linarith)]
  rw [if_neg (show ¬g ≤ (1/6:ℝ) by linarith)]
  rw [if_neg (show ¬g ≤ (4/15:ℝ) by linarith)]
  rw [if_pos d]
theorem d6(g:ℝ)(a:(7/15:ℝ)<g)(b:g<(202/177:ℝ))(c:(7/15:ℝ) ≤ g)(d:g ≤ (2/3:ℝ)):D g=(15/4:ℝ)*g+(-7/4:ℝ):=by
  have C:(7/15:ℝ)<g:=a
  unfold D
  rw [if_neg (show g≠(0:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(1/9:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(1/8:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(1/6:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(4/15:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(7/15:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(202/177:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(38/27:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(37/26:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(32/21:ℝ) by intro E;linarith)]
  rw [if_neg (show ¬g ≤ (1/9:ℝ) by linarith)]
  rw [if_neg (show ¬g ≤ (1/8:ℝ) by linarith)]
  rw [if_neg (show ¬g ≤ (2/15:ℝ) by linarith)]
  rw [if_neg (show ¬g ≤ (1/6:ℝ) by linarith)]
  rw [if_neg (show ¬g ≤ (4/15:ℝ) by linarith)]
  rw [if_neg (show ¬g ≤ (7/15:ℝ) by linarith)]
  rw [if_pos d]
theorem d7(g:ℝ)(a:(7/15:ℝ)<g)(b:g<(202/177:ℝ))(c:(2/3:ℝ) ≤ g)(d:g ≤ (7/9:ℝ)):D g=(-13/18:ℝ)*g+(133/108:ℝ):=by
  by_cases K:g=(2/3:ℝ)
  · subst g;norm_num [D]
  have C:(2/3:ℝ)<g:=lt_of_le_of_ne c (Ne.symm K)
  unfold D
  rw [if_neg (show g≠(0:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(1/9:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(1/8:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(1/6:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(4/15:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(7/15:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(202/177:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(38/27:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(37/26:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(32/21:ℝ) by intro E;linarith)]
  rw [if_neg (show ¬g ≤ (1/9:ℝ) by linarith)]
  rw [if_neg (show ¬g ≤ (1/8:ℝ) by linarith)]
  rw [if_neg (show ¬g ≤ (2/15:ℝ) by linarith)]
  rw [if_neg (show ¬g ≤ (1/6:ℝ) by linarith)]
  rw [if_neg (show ¬g ≤ (4/15:ℝ) by linarith)]
  rw [if_neg (show ¬g ≤ (7/15:ℝ) by linarith)]
  rw [if_neg (show ¬g ≤ (2/3:ℝ) by linarith)]
  rw [if_pos d]
theorem d8(g:ℝ)(a:(7/15:ℝ)<g)(b:g<(202/177:ℝ))(c:(7/9:ℝ) ≤ g)(d:g ≤ (482/615:ℝ)):D g=(-251/198:ℝ)*g+(1967/1188:ℝ):=by
  by_cases K:g=(7/9:ℝ)
  · subst g;norm_num [D]
  have C:(7/9:ℝ)<g:=lt_of_le_of_ne c (Ne.symm K)
  unfold D
  rw [if_neg (show g≠(0:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(1/9:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(1/8:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(1/6:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(4/15:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(7/15:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(202/177:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(38/27:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(37/26:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(32/21:ℝ) by intro E;linarith)]
  rw [if_neg (show ¬g ≤ (1/9:ℝ) by linarith)]
  rw [if_neg (show ¬g ≤ (1/8:ℝ) by linarith)]
  rw [if_neg (show ¬g ≤ (2/15:ℝ) by linarith)]
  rw [if_neg (show ¬g ≤ (1/6:ℝ) by linarith)]
  rw [if_neg (show ¬g ≤ (4/15:ℝ) by linarith)]
  rw [if_neg (show ¬g ≤ (7/15:ℝ) by linarith)]
  rw [if_neg (show ¬g ≤ (2/3:ℝ) by linarith)]
  rw [if_neg (show ¬g ≤ (7/9:ℝ) by linarith)]
  rw [if_pos d]
theorem d9(g:ℝ)(a:(7/15:ℝ)<g)(b:g<(202/177:ℝ))(c:(482/615:ℝ) ≤ g)(d:g ≤ (154/159:ℝ)):D g=(-3/4:ℝ)*g+(5/4:ℝ):=by
  by_cases K:g=(482/615:ℝ)
  · subst g;norm_num [D]
  have C:(482/615:ℝ)<g:=lt_of_le_of_ne c (Ne.symm K)
  unfold D
  rw [if_neg (show g≠(0:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(1/9:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(1/8:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(1/6:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(4/15:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(7/15:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(202/177:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(38/27:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(37/26:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(32/21:ℝ) by intro E;linarith)]
  rw [if_neg (show ¬g ≤ (1/9:ℝ) by linarith)]
  rw [if_neg (show ¬g ≤ (1/8:ℝ) by linarith)]
  rw [if_neg (show ¬g ≤ (2/15:ℝ) by linarith)]
  rw [if_neg (show ¬g ≤ (1/6:ℝ) by linarith)]
  rw [if_neg (show ¬g ≤ (4/15:ℝ) by linarith)]
  rw [if_neg (show ¬g ≤ (7/15:ℝ) by linarith)]
  rw [if_neg (show ¬g ≤ (2/3:ℝ) by linarith)]
  rw [if_neg (show ¬g ≤ (7/9:ℝ) by linarith)]
  rw [if_neg (show ¬g ≤ (482/615:ℝ) by linarith)]
  rw [if_pos d]
theorem d10(g:ℝ)(a:(7/15:ℝ)<g)(b:g<(202/177:ℝ))(c:(154/159:ℝ) ≤ g)(d:g ≤ (23/21:ℝ)):D g=(-293/108:ℝ)*g+(1021/324:ℝ):=by
  by_cases K:g=(154/159:ℝ)
  · subst g;norm_num [D]
  have C:(154/159:ℝ)<g:=lt_of_le_of_ne c (Ne.symm K)
  unfold D
  rw [if_neg (show g≠(0:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(1/9:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(1/8:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(1/6:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(4/15:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(7/15:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(202/177:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(38/27:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(37/26:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(32/21:ℝ) by intro E;linarith)]
  rw [if_neg (show ¬g ≤ (1/9:ℝ) by linarith)]
  rw [if_neg (show ¬g ≤ (1/8:ℝ) by linarith)]
  rw [if_neg (show ¬g ≤ (2/15:ℝ) by linarith)]
  rw [if_neg (show ¬g ≤ (1/6:ℝ) by linarith)]
  rw [if_neg (show ¬g ≤ (4/15:ℝ) by linarith)]
  rw [if_neg (show ¬g ≤ (7/15:ℝ) by linarith)]
  rw [if_neg (show ¬g ≤ (2/3:ℝ) by linarith)]
  rw [if_neg (show ¬g ≤ (7/9:ℝ) by linarith)]
  rw [if_neg (show ¬g ≤ (482/615:ℝ) by linarith)]
  rw [if_neg (show ¬g ≤ (154/159:ℝ) by linarith)]
  rw [if_pos d]
theorem d11(g:ℝ)(a:(7/15:ℝ)<g)(b:g<(202/177:ℝ))(c:(23/21:ℝ) ≤ g)(d:g ≤ (202/177:ℝ)):D g=(-2006/513:ℝ)*g+(6868/1539:ℝ):=by
  by_cases K:g=(23/21:ℝ)
  · subst g;norm_num [D]
  have C:(23/21:ℝ)<g:=lt_of_le_of_ne c (Ne.symm K)
  unfold D
  rw [if_neg (show g≠(0:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(1/9:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(1/8:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(1/6:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(4/15:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(7/15:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(202/177:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(38/27:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(37/26:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(32/21:ℝ) by intro E;linarith)]
  rw [if_neg (show ¬g ≤ (1/9:ℝ) by linarith)]
  rw [if_neg (show ¬g ≤ (1/8:ℝ) by linarith)]
  rw [if_neg (show ¬g ≤ (2/15:ℝ) by linarith)]
  rw [if_neg (show ¬g ≤ (1/6:ℝ) by linarith)]
  rw [if_neg (show ¬g ≤ (4/15:ℝ) by linarith)]
  rw [if_neg (show ¬g ≤ (7/15:ℝ) by linarith)]
  rw [if_neg (show ¬g ≤ (2/3:ℝ) by linarith)]
  rw [if_neg (show ¬g ≤ (7/9:ℝ) by linarith)]
  rw [if_neg (show ¬g ≤ (482/615:ℝ) by linarith)]
  rw [if_neg (show ¬g ≤ (154/159:ℝ) by linarith)]
  rw [if_neg (show ¬g ≤ (23/21:ℝ) by linarith)]
  rw [if_pos d]
theorem d12(g:ℝ)(a:(202/177:ℝ)<g)(b:g<(38/27:ℝ))(c:(202/177:ℝ) ≤ g)(d:g ≤ (38/27:ℝ)):D g=(0:ℝ)*g+(0:ℝ):=by
  have C:(202/177:ℝ)<g:=a
  unfold D
  rw [if_neg (show g≠(0:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(1/9:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(1/8:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(1/6:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(4/15:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(7/15:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(202/177:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(38/27:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(37/26:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(32/21:ℝ) by intro E;linarith)]
  rw [if_neg (show ¬g ≤ (1/9:ℝ) by linarith)]
  rw [if_neg (show ¬g ≤ (1/8:ℝ) by linarith)]
  rw [if_neg (show ¬g ≤ (2/15:ℝ) by linarith)]
  rw [if_neg (show ¬g ≤ (1/6:ℝ) by linarith)]
  rw [if_neg (show ¬g ≤ (4/15:ℝ) by linarith)]
  rw [if_neg (show ¬g ≤ (7/15:ℝ) by linarith)]
  rw [if_neg (show ¬g ≤ (2/3:ℝ) by linarith)]
  rw [if_neg (show ¬g ≤ (7/9:ℝ) by linarith)]
  rw [if_neg (show ¬g ≤ (482/615:ℝ) by linarith)]
  rw [if_neg (show ¬g ≤ (154/159:ℝ) by linarith)]
  rw [if_neg (show ¬g ≤ (23/21:ℝ) by linarith)]
  rw [if_neg (show ¬g ≤ (202/177:ℝ) by linarith)]
  rw [if_pos d]
theorem d13(g:ℝ)(a:(38/27:ℝ)<g)(b:g<(37/26:ℝ))(c:(38/27:ℝ) ≤ g)(d:g ≤ (37/26:ℝ)):D g=(0:ℝ)*g+(0:ℝ):=by
  have C:(38/27:ℝ)<g:=a
  unfold D
  rw [if_neg (show g≠(0:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(1/9:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(1/8:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(1/6:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(4/15:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(7/15:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(202/177:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(38/27:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(37/26:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(32/21:ℝ) by intro E;linarith)]
  rw [if_neg (show ¬g ≤ (1/9:ℝ) by linarith)]
  rw [if_neg (show ¬g ≤ (1/8:ℝ) by linarith)]
  rw [if_neg (show ¬g ≤ (2/15:ℝ) by linarith)]
  rw [if_neg (show ¬g ≤ (1/6:ℝ) by linarith)]
  rw [if_neg (show ¬g ≤ (4/15:ℝ) by linarith)]
  rw [if_neg (show ¬g ≤ (7/15:ℝ) by linarith)]
  rw [if_neg (show ¬g ≤ (2/3:ℝ) by linarith)]
  rw [if_neg (show ¬g ≤ (7/9:ℝ) by linarith)]
  rw [if_neg (show ¬g ≤ (482/615:ℝ) by linarith)]
  rw [if_neg (show ¬g ≤ (154/159:ℝ) by linarith)]
  rw [if_neg (show ¬g ≤ (23/21:ℝ) by linarith)]
  rw [if_neg (show ¬g ≤ (202/177:ℝ) by linarith)]
  rw [if_neg (show ¬g ≤ (38/27:ℝ) by linarith)]
  rw [if_pos d]
theorem d14(g:ℝ)(a:(37/26:ℝ)<g)(b:g<(32/21:ℝ))(c:(37/26:ℝ) ≤ g)(d:g ≤ (32/21:ℝ)):D g=(-196/33:ℝ)*g+(896/99:ℝ):=by
  have C:(37/26:ℝ)<g:=a
  unfold D
  rw [if_neg (show g≠(0:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(1/9:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(1/8:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(1/6:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(4/15:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(7/15:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(202/177:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(38/27:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(37/26:ℝ) by intro E;linarith)]
  rw [if_neg (show g≠(32/21:ℝ) by intro E;linarith)]
  rw [if_neg (show ¬g ≤ (1/9:ℝ) by linarith)]
  rw [if_neg (show ¬g ≤ (1/8:ℝ) by linarith)]
  rw [if_neg (show ¬g ≤ (2/15:ℝ) by linarith)]
  rw [if_neg (show ¬g ≤ (1/6:ℝ) by linarith)]
  rw [if_neg (show ¬g ≤ (4/15:ℝ) by linarith)]
  rw [if_neg (show ¬g ≤ (7/15:ℝ) by linarith)]
  rw [if_neg (show ¬g ≤ (2/3:ℝ) by linarith)]
  rw [if_neg (show ¬g ≤ (7/9:ℝ) by linarith)]
  rw [if_neg (show ¬g ≤ (482/615:ℝ) by linarith)]
  rw [if_neg (show ¬g ≤ (154/159:ℝ) by linarith)]
  rw [if_neg (show ¬g ≤ (23/21:ℝ) by linarith)]
  rw [if_neg (show ¬g ≤ (202/177:ℝ) by linarith)]
  rw [if_neg (show ¬g ≤ (38/27:ℝ) by linarith)]
  rw [if_neg (show ¬g ≤ (37/26:ℝ) by linarith)]
theorem partition(g:ℝ)(gl:0≤g)(gu:g≤32/21):
    g=(0:ℝ)∨
    g=(1/9:ℝ)∨
    g=(1/8:ℝ)∨
    g=(1/6:ℝ)∨
    g=(4/15:ℝ)∨
    g=(7/15:ℝ)∨
    g=(202/177:ℝ)∨
    g=(38/27:ℝ)∨
    g=(37/26:ℝ)∨
    g=(32/21:ℝ)∨
    ((0:ℝ)<g∧g<(1/9:ℝ)∧(0:ℝ) ≤ g∧g ≤ (1/9:ℝ))∨
    ((1/9:ℝ)<g∧g<(1/8:ℝ)∧(1/9:ℝ) ≤ g∧g ≤ (1/8:ℝ))∨
    ((1/8:ℝ)<g∧g<(1/6:ℝ)∧(1/8:ℝ) ≤ g∧g < (2/15:ℝ))∨
    ((1/8:ℝ)<g∧g<(1/6:ℝ)∧(2/15:ℝ) ≤ g∧g ≤ (1/6:ℝ))∨
    ((1/6:ℝ)<g∧g<(4/15:ℝ)∧(1/6:ℝ) ≤ g∧g ≤ (4/15:ℝ))∨
    ((4/15:ℝ)<g∧g<(7/15:ℝ)∧(4/15:ℝ) ≤ g∧g ≤ (7/15:ℝ))∨
    ((7/15:ℝ)<g∧g<(202/177:ℝ)∧(7/15:ℝ) ≤ g∧g ≤ (2/3:ℝ))∨
    ((7/15:ℝ)<g∧g<(202/177:ℝ)∧(2/3:ℝ) ≤ g∧g ≤ (7/9:ℝ))∨
    ((7/15:ℝ)<g∧g<(202/177:ℝ)∧(7/9:ℝ) ≤ g∧g ≤ (482/615:ℝ))∨
    ((7/15:ℝ)<g∧g<(202/177:ℝ)∧(482/615:ℝ) ≤ g∧g ≤ (154/159:ℝ))∨
    ((7/15:ℝ)<g∧g<(202/177:ℝ)∧(154/159:ℝ) ≤ g∧g ≤ (23/21:ℝ))∨
    ((7/15:ℝ)<g∧g<(202/177:ℝ)∧(23/21:ℝ) ≤ g∧g ≤ (202/177:ℝ))∨
    ((202/177:ℝ)<g∧g<(38/27:ℝ)∧(202/177:ℝ) ≤ g∧g ≤ (38/27:ℝ))∨
    ((38/27:ℝ)<g∧g<(37/26:ℝ)∧(38/27:ℝ) ≤ g∧g ≤ (37/26:ℝ))∨
    ((37/26:ℝ)<g∧g<(32/21:ℝ)∧(37/26:ℝ) ≤ g∧g ≤ (32/21:ℝ)):=by
  by_cases e0:g=(0:ℝ)
  · exact Or.inl e0
  by_cases e1:g=(1/9:ℝ)
  · exact Or.inr (Or.inl e1)
  by_cases e2:g=(1/8:ℝ)
  · exact Or.inr (Or.inr (Or.inl e2))
  by_cases e3:g=(1/6:ℝ)
  · exact Or.inr (Or.inr (Or.inr (Or.inl e3)))
  by_cases e4:g=(4/15:ℝ)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e4))))
  by_cases e5:g=(7/15:ℝ)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e5)))))
  by_cases e6:g=(202/177:ℝ)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e6))))))
  by_cases e7:g=(38/27:ℝ)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e7)))))))
  by_cases e8:g=(37/26:ℝ)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e8))))))))
  by_cases e9:g=(32/21:ℝ)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e9)))))))))
  by_cases c0:g ≤ (1/9:ℝ)
  · apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inl
    have A:(0:ℝ)≤g:=by linarith
    have B:g≤(1/9:ℝ):=by linarith
    exact ⟨lt_of_le_of_ne A (Ne.symm e0),lt_of_le_of_ne B e1,by linarith,by linarith⟩
  by_cases c1:g ≤ (1/8:ℝ)
  · apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inl
    have A:(1/9:ℝ)≤g:=by linarith
    have B:g≤(1/8:ℝ):=by linarith
    exact ⟨lt_of_le_of_ne A (Ne.symm e1),lt_of_le_of_ne B e2,by linarith,by linarith⟩
  by_cases c2:g < (2/15:ℝ)
  · apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inl
    have A:(1/8:ℝ)≤g:=by linarith
    have B:g≤(1/6:ℝ):=by linarith
    exact ⟨lt_of_le_of_ne A (Ne.symm e2),lt_of_le_of_ne B e3,by linarith,by linarith⟩
  by_cases c3:g ≤ (1/6:ℝ)
  · apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inl
    have A:(1/8:ℝ)≤g:=by linarith
    have B:g≤(1/6:ℝ):=by linarith
    exact ⟨lt_of_le_of_ne A (Ne.symm e2),lt_of_le_of_ne B e3,by linarith,by linarith⟩
  by_cases c4:g ≤ (4/15:ℝ)
  · apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inl
    have A:(1/6:ℝ)≤g:=by linarith
    have B:g≤(4/15:ℝ):=by linarith
    exact ⟨lt_of_le_of_ne A (Ne.symm e3),lt_of_le_of_ne B e4,by linarith,by linarith⟩
  by_cases c5:g ≤ (7/15:ℝ)
  · apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inl
    have A:(4/15:ℝ)≤g:=by linarith
    have B:g≤(7/15:ℝ):=by linarith
    exact ⟨lt_of_le_of_ne A (Ne.symm e4),lt_of_le_of_ne B e5,by linarith,by linarith⟩
  by_cases c6:g ≤ (2/3:ℝ)
  · apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inl
    have A:(7/15:ℝ)≤g:=by linarith
    have B:g≤(202/177:ℝ):=by linarith
    exact ⟨lt_of_le_of_ne A (Ne.symm e5),lt_of_le_of_ne B e6,by linarith,by linarith⟩
  by_cases c7:g ≤ (7/9:ℝ)
  · apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inl
    have A:(7/15:ℝ)≤g:=by linarith
    have B:g≤(202/177:ℝ):=by linarith
    exact ⟨lt_of_le_of_ne A (Ne.symm e5),lt_of_le_of_ne B e6,by linarith,by linarith⟩
  by_cases c8:g ≤ (482/615:ℝ)
  · apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inl
    have A:(7/15:ℝ)≤g:=by linarith
    have B:g≤(202/177:ℝ):=by linarith
    exact ⟨lt_of_le_of_ne A (Ne.symm e5),lt_of_le_of_ne B e6,by linarith,by linarith⟩
  by_cases c9:g ≤ (154/159:ℝ)
  · apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inl
    have A:(7/15:ℝ)≤g:=by linarith
    have B:g≤(202/177:ℝ):=by linarith
    exact ⟨lt_of_le_of_ne A (Ne.symm e5),lt_of_le_of_ne B e6,by linarith,by linarith⟩
  by_cases c10:g ≤ (23/21:ℝ)
  · apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inl
    have A:(7/15:ℝ)≤g:=by linarith
    have B:g≤(202/177:ℝ):=by linarith
    exact ⟨lt_of_le_of_ne A (Ne.symm e5),lt_of_le_of_ne B e6,by linarith,by linarith⟩
  by_cases c11:g ≤ (202/177:ℝ)
  · apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inl
    have A:(7/15:ℝ)≤g:=by linarith
    have B:g≤(202/177:ℝ):=by linarith
    exact ⟨lt_of_le_of_ne A (Ne.symm e5),lt_of_le_of_ne B e6,by linarith,by linarith⟩
  by_cases c12:g ≤ (38/27:ℝ)
  · apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inl
    have A:(202/177:ℝ)≤g:=by linarith
    have B:g≤(38/27:ℝ):=by linarith
    exact ⟨lt_of_le_of_ne A (Ne.symm e6),lt_of_le_of_ne B e7,by linarith,by linarith⟩
  by_cases c13:g ≤ (37/26:ℝ)
  · apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inl
    have A:(38/27:ℝ)≤g:=by linarith
    have B:g≤(37/26:ℝ):=by linarith
    exact ⟨lt_of_le_of_ne A (Ne.symm e7),lt_of_le_of_ne B e8,by linarith,by linarith⟩
  apply Or.inr
  apply Or.inr
  apply Or.inr
  apply Or.inr
  apply Or.inr
  apply Or.inr
  apply Or.inr
  apply Or.inr
  apply Or.inr
  apply Or.inr
  apply Or.inr
  apply Or.inr
  apply Or.inr
  apply Or.inr
  apply Or.inr
  apply Or.inr
  apply Or.inr
  apply Or.inr
  apply Or.inr
  apply Or.inr
  apply Or.inr
  apply Or.inr
  apply Or.inr
  apply Or.inr
  have A:(37/26:ℝ)≤g:=by linarith
  have B:g≤(32/21:ℝ):=by linarith
  exact ⟨lt_of_le_of_ne A (Ne.symm e8),lt_of_le_of_ne B e9,by linarith,by linarith⟩
theorem maximum(g:ℝ)(gl:0≤g)(gu:g≤32/21):D g≤3/4∧(D g=3/4↔g=2/3):=by
  rcases partition g gl gu with E0 | E1 | E2 | E3 | E4 | E5 | E6 | E7 | E8 | E9 | ⟨a0,b0,c0,u0⟩ | ⟨a1,b1,c1,u1⟩ | ⟨a2,b2,c2,u2⟩ | ⟨a3,b3,c3,u3⟩ | ⟨a4,b4,c4,u4⟩ | ⟨a5,b5,c5,u5⟩ | ⟨a6,b6,c6,u6⟩ | ⟨a7,b7,c7,u7⟩ | ⟨a8,b8,c8,u8⟩ | ⟨a9,b9,c9,u9⟩ | ⟨a10,b10,c10,u10⟩ | ⟨a11,b11,c11,u11⟩ | ⟨a12,b12,c12,u12⟩ | ⟨a13,b13,c13,u13⟩ | ⟨a14,b14,c14,u14⟩
  · subst g;rw [dE0];norm_num
  · subst g;rw [dE1];norm_num
  · subst g;rw [dE2];norm_num
  · subst g;rw [dE3];norm_num
  · subst g;rw [dE4];norm_num
  · subst g;rw [dE5];norm_num
  · subst g;rw [dE6];norm_num
  · subst g;rw [dE7];norm_num
  · subst g;rw [dE8];norm_num
  · subst g;rw [dE9];norm_num
  · rw [d0 g a0 b0 c0 u0]
    constructor
    · linarith
    · constructor <;> intro E <;> linarith
  · rw [d1 g a1 b1 c1 u1]
    constructor
    · linarith
    · constructor <;> intro E <;> linarith
  · rw [d2 g a2 b2 c2 u2.le]
    constructor
    · linarith
    · constructor <;> intro E <;> linarith
  · rw [d3 g a3 b3 c3 u3]
    constructor
    · linarith
    · constructor <;> intro E <;> linarith
  · rw [d4 g a4 b4 c4 u4]
    constructor
    · linarith
    · constructor <;> intro E <;> linarith
  · rw [d5 g a5 b5 c5 u5]
    constructor
    · linarith
    · constructor <;> intro E <;> linarith
  · rw [d6 g a6 b6 c6 u6]
    constructor
    · linarith
    · constructor <;> intro E <;> linarith
  · rw [d7 g a7 b7 c7 u7]
    constructor
    · linarith
    · constructor <;> intro E <;> linarith
  · rw [d8 g a8 b8 c8 u8]
    constructor
    · linarith
    · constructor <;> intro E <;> linarith
  · rw [d9 g a9 b9 c9 u9]
    constructor
    · linarith
    · constructor <;> intro E <;> linarith
  · rw [d10 g a10 b10 c10 u10]
    constructor
    · linarith
    · constructor <;> intro E <;> linarith
  · rw [d11 g a11 b11 c11 u11]
    constructor
    · linarith
    · constructor <;> intro E <;> linarith
  · rw [d12 g a12 b12 c12 u12]
    constructor
    · linarith
    · constructor <;> intro E <;> linarith
  · rw [d13 g a13 b13 c13 u13]
    constructor
    · linarith
    · constructor <;> intro E <;> linarith
  · rw [d14 g a14 b14 c14 u14]
    constructor
    · linarith
    · constructor <;> intro E <;> linarith
#print axioms maximum
end
end MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.DiameterGrid.DiameterProfile
