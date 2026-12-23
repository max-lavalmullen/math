import MathProofs.OrderValueSharpGlobal.Core.CenteredPacket
import MathProofs.OrderValueSharpGlobal.Core.SharpModel
import MathProofs.OrderValueSharpGlobal.Core.DualRows

namespace SharpIntervals
open OrderValue
noncomputable section

/-- Dual hinge inequality is valid for both possible orientations of each
opposing-cap gap. No sign requirement on z-p or y-x. -/
theorem abs_dual_actual {n m l : ℕ} (X : Law n) (Y : Law m) (Z : Law l)
    {a b k : ℝ} (hx : mu X=a) (hy : mu Y=b) (hz : mu Z=1)
    (ha0 : 0≤a) (hab : a<b) (hb1 : b<1) (hk : 0≤k)
    (h2 : 0<a-(cap X 1+cap Z a)/2)
    (h3 : 0<a-(cap X b+cap Y a)/2) :
    let x := cap X b
    let y := cap Y a
    let z := cap Z a
    let p := cap X 1
    let s := (p-x)/(1-b)
    let t₂ := a-(p+z)/2
    let t₃ := a-(x+y)/2
    let d₂ := |p-z|
    let d₃ := |x-y|
    let α := k*(1-s)/2
    let H := fun u => hingeTop (b-y) t₂ (1-a) d₂ u k
    let T := fun u => thirdTop (1-z) (1-b) t₃ (b-a) d₃ u k b
    12*(R3 X Y Z-H3 X Y Z)-k*(3*H3 X Y Z) ≤
      max (H (α-s)+T (α+s)) (H (α+s)+T (α-s))-k*(2+a-p+t₂) := by
  dsimp only
  let x := cap X b
  let y := cap Y a
  let z := cap Z a
  let p := cap X 1
  let u := cap Y 1
  let v := cap Z b
  let J1 := sharpRowTent X 1 b u v
  let J2 := sharpRowTent Y 1 a p z
  let J3 := sharpRowTent Z b a x y
  let H1 := sharpRowStop X 1 b u v
  let H2 := sharpRowStop Y 1 a p z
  let H3' := sharpRowStop Z b a x y
  have Hb : 0≤b := ha0.trans hab.le
  have Ha1 : a<1 := hab.trans hb1
  have xle : x≤a := by dsimp [x]; rw [←hx]; exact (cap_bounds X b Hb).2.1
  have yle : y≤a := (cap_bounds Y a ha0).2.2
  have zle : z≤a := (cap_bounds Z a ha0).2.2
  have ple : p≤a := by dsimp [p]; rw [←hx]; exact (cap_bounds X 1 zero_le_one).2.1
  have ule : u≤b := by dsimp [u]; rw [←hy]; exact (cap_bounds Y 1 zero_le_one).2.1
  have vle : v≤b := (cap_bounds Z b Hb).2.2
  have E0 := sub_nonneg.mpr ule
  have EB : b-u≤b-y := by dsimp [u,y]; exact sub_le_sub_left (cap_steps Y a 1 Ha1.le).1 b
  have WV : 0≤1-b+(b-v) := by linarith only [vle,hb1]
  have ZV : z≤v := (cap_steps Z a b hab.le).1
  have WZ : 1-b+(b-v)≤1-z := by linarith only [ZV]
  have hAbs : |u-v|=|(b-u)-(b-v)| := by
    rw [show b-u-(b-v) = -(u-v) by ring, abs_neg]
  have S₁ := sharp_row_stats X hb1 zero_le_one ule vle
  have S₂ := sharp_row_stats Y Ha1 zero_le_one ple zle
  have S₃ := sharp_row_stats Z hab Hb xle yle
  dsimp only at S₁ S₂ S₃
  change 0≤(p-x)/(1-b) ∧ J1≤ |u-v| *((p-x)/(1-b)) ∧ _ at S₁
  rw [hAbs,hx] at S₁
  rw [hy] at S₂
  rw [hz] at S₃
  have hJ1 : J1≤((p-x)/(1-b))* |(b-u)-(b-v)| := by
    simpa only [mul_comm] using S₁.2.1
  have hH1 : 1+a-p+(1-(p-x)/(1-b))*((b-u)+(b-v))/2≤H1 := by
    convert S₁.2.2.2.2.1 using 1 <;> dsimp [H1] <;> ring
  have e2 : (b-y-(b-u))/(1-a)=(u-y)/(1-a) := by congr 1; ring
  have e3 : (1-z-(1-b+(b-v)))/(b-a)=(v-z)/(b-a) := by congr 1; ring
  have J2q : J2≤ |p-z| *((b-y-(b-u))/(1-a)) := by
    rw [e2]
    exact S₂.2.1
  have J2t : J2≤ |p-z| *((b-u)/(a-(p+z)/2)) := by
    rw [←mul_div_assoc]
    exact (le_div_iff₀ h2).mpr (by rw [mul_comm]; exact S₂.2.2.1)
  have J3q : J3≤ |x-y| *((1-z-(1-b+(b-v)))/(b-a)) := by
    rw [e3]
    exact S₃.2.1
  have J3t : J3≤ |x-y| *((1-b+(b-v))/(a-(x+y)/2)) := by
    rw [show 1-b+(b-v)=1-v by ring,←mul_div_assoc]
    exact (le_div_iff₀ h3).mpr (by rw [mul_comm]; exact S₃.2.2.1)
  have HH2 : 1+(a-(p+z)/2)+max 0 (b-u-((b-y-(b-u))/(1-a))*(a-(p+z)/2))≤H2 := by
    rw [e2,add_max]
    apply max_le <;> linarith only [S₂.2.2.2.1,S₂.2.2.2.2.1]
  have HH3 : b+(a-(x+y)/2)+max 0 (1-b+(b-v)-((1-z-(1-b+(b-v)))/(b-a))*(a-(x+y)/2))≤H3' := by
    rw [e3,add_max]
    apply max_le <;> linarith only [S₃.2.2.2.1,S₃.2.2.2.2.1]
  have A := dual_rows_bound h2 h3 (sub_pos.mpr Ha1) (sub_pos.mpr hab)
    hk E0 EB WV WZ hJ1 J2q J2t J3q J3t hH1 HH2 S₃.2.2.2.2.2 HH3
  have rr := sharp_rows_identification X Y Z hx hy hz
  dsimp only at rr
  rw [rr.1,rr.2]
  exact A

#print axioms abs_dual_actual
end
end SharpIntervals
