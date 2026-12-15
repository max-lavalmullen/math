import MathProofs.ThreeWiseSharp.OddTVWindow
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace OddTVFive
noncomputable section

def xHigh (k : ℕ) (l d : ℝ) : ℝ := 1/5+(l-d)/k
def xLow (k : ℕ) (l : ℝ) : ℝ := 1/5-l/(5-k:ℕ)
def g (k : ℕ) (l d : ℝ) : ℝ :=
  let u := xHigh k l d
  let v := xLow k l
  let w := u+d
  w+(1-w)*(1-(1-u)^(k-1)*(1-v)^(5-k)+u^(k-1)*v^(5-k))

theorem omit_four_high (l d : ℝ) (hl : 0≤l) (hlb : l≤1/5)
    (hd : 0≤d) (hdb : d≤l) : g 3 l d≤g 4 l d := by
  by_cases H : l=0
  · have E : d=0 := by linarith
    rw [H,E]; norm_num [g,xHigh,xLow]
  have hlp : 0<l := lt_of_le_of_ne hl (Ne.symm H)
  let z := 5*l
  let t := d/l
  have hz0 : 0≤z := by dsimp [z]; positivity
  have hz1 : 0≤1-z := by dsimp [z]; linarith
  have ht0 : 0≤t := div_nonneg hd hl
  have ht1 : 0≤1-t := sub_nonneg.mpr ((div_le_one hlp).mpr hdb)
  have hdl : l*t=d := by unfold t; rw [mul_comm,div_mul_cancel₀ _ hlp.ne']
  have E : g 4 l (l*t)-g 3 l (l*t) =
    l*((1-z)^3*((1/1500:ℝ)*(1-t)^4+4*(1/2000:ℝ)*t*(1-t)^3+
      6*(1/3000:ℝ)*t^2*(1-t)^2+4*(1/6000:ℝ)*t^3*(1-t))+
      3*z*(1-z)^2*((389/54000:ℝ)*(1-t)^4+4*(151/21600:ℝ)*t*(1-t)^3+
      6*(457/64800:ℝ)*t^2*(1-t)^2+4*(133/18000:ℝ)*t^3*(1-t)+(1/125:ℝ)*t^4)+
      3*z^2*(1-z)*((2377/216000:ℝ)*(1-t)^4+4*(1049/96000:ℝ)*t*(1-t)^3+
      6*(1837/162000:ℝ)*t^2*(1-t)^2+4*(37/3000:ℝ)*t^3*(1-t)+(7/500:ℝ)*t^4)+
      z^3*((10853/864000:ℝ)*(1-t)^4+4*(11237/864000:ℝ)*t*(1-t)^3+
      6*(373/27000:ℝ)*t^2*(1-t)^2+4*(23/1500:ℝ)*t^3*(1-t)+(9/500:ℝ)*t^4)) := by
    unfold g xHigh xLow z
    norm_num
    ring
  rw [hdl] at E
  apply sub_nonneg.mp
  rw [E]
  positivity

theorem actual_four_high_dominated (l w u v : ℝ)
    (F : OddTVBranch.Feasible 4 3 l w u v) :
    ∃ w' u' v', OddTVBranch.Feasible 4 2 l w' u' v' ∧
      OddTVBranch.levelScore 4 2 w' u' v' ≤ OddTVBranch.levelScore 4 3 w u v := by
  let d := w-u
  have hbase : OddTVBranch.base 4=(1/5:ℝ) := by norm_num [OddTVBranch.base]
  have A := F.upperMass
  have B := F.lowerMass
  have C := F.ua
  have D := F.va
  have Hd : 0≤d := sub_nonneg.mpr F.uw
  norm_num [hbase] at A B C D
  have Hdl : d≤l := by unfold d; linarith only [A,C]
  have hl : 0≤l := Hd.trans Hdl
  have hL : l≤1/5 := by linarith only [B,F.vzero]
  let u' := xHigh 3 l d
  let v' := xLow 3 l
  let w' := u'+d
  have hU : u=xHigh 4 l d := by unfold xHigh d; norm_num; linarith only [A]
  have hV : v=xLow 4 l := by unfold xLow; norm_num; linarith only [B]
  have hW : w=xHigh 4 l d+d := by unfold d; linarith only [hU]
  have F' : OddTVBranch.Feasible 4 2 l w' u' v' := by
    refine ⟨by decide,?_,?_,?_,by unfold w'; linarith only [Hd],?_,?_,?_,?_⟩
    all_goals
      dsimp [w',u',v',xHigh,xLow]
      norm_num [hbase]
      linarith only [hl,hL,Hd,Hdl]
  refine ⟨w',u',v',F',?_⟩
  change g 3 l d≤OddTVBranch.levelScore 4 3 w u v
  have H := omit_four_high l d hl hL Hd Hdl
  simpa only [g,OddTVBranch.levelScore,hU,hV,hW] using H

#print axioms omit_four_high
#print axioms actual_four_high_dominated
end
end OddTVFive
