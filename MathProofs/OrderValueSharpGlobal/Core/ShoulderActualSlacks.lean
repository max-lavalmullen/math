import MathProofs.OrderValueSharpGlobal.Core.ShoulderSlack
namespace SharpIntervals
open OrderValue
noncomputable section
theorem shoulder_actual_slacks {n m k : ℕ} (X : Law n) (Y : Law m) (Z : Law k)
    {a b : ℝ} (hx : mu X=a) (hy : mu Y=b) (hz : mu Z=1)
    (ha : 1/2≤a) (ha' : a≤3/5) (hab : a≤b) (hb : b≤1) :
    let p:=cap X 1
    let x:=cap X b
    let y:=cap Y a
    let z:=cap Z a
    let u:=cap Y 1
    let v:=cap Z b
    let r₂:=sharpRowTent Y 1 a p z/a
    let r₃:=sharpRowTent Z b a x y/a
    let P₁:=sharpRowStop X 1 b u v-(a+1+(b-u)/2-2*p)
    let P₂:=sharpRowStop Y 1 a p z-(1+a/2-p/2)
    let P₃:=sharpRowStop Z b a x y-1
    let L:=b-a+(a-y)+p/2-(1-a/2)*r₂
    let E:=b-u-(a/2)*r₂+p/2
    let U:=1-r₃
    0≤L ∧ 0≤E ∧ 0≤P₁ ∧ 0≤P₂ ∧ 0≤P₃ ∧ 0≤U ∧
      12*(R3 X Y Z-H3 X Y Z)-exactK*(3*H3 X Y Z)+
        shoulderSlope a exactK*L+(exactK/2)*E+exactK*(P₁+P₂+P₃)+a*U ≤
          shoulderBase a exactK+shoulderSlope a exactK*(b-(1-a/2))+3*p+(a-y) := by
  dsimp only
  let p:=cap X 1
  let x:=cap X b
  let y:=cap Y a
  let z:=cap Z a
  let u:=cap Y 1
  let v:=cap Z b
  let J₁:=sharpRowTent X 1 b u v
  let J₂:=sharpRowTent Y 1 a p z
  let J₃:=sharpRowTent Z b a x y
  let H₁:=sharpRowStop X 1 b u v
  let H₂:=sharpRowStop Y 1 a p z
  let H₃:=sharpRowStop Z b a x y
  have a0 : 0<a := by linarith
  have a1 : a<1 := by linarith
  have b0 : 0≤b := a0.le.trans hab
  have PP := cap_bounds X 1 zero_le_one
  have P0 : 0≤p := PP.1
  have PA : p≤a := by rw [←hx]; exact PP.2.1
  have XX := cap_bounds X b b0
  have X0 : 0≤x := XX.1
  have XA : x≤a := by rw [←hx]; exact XX.2.1
  have XP : x≤p := (cap_steps X b 1 hb).1
  have YY := cap_bounds Y a a0.le
  have Y0 : 0≤y := YY.1
  have YA : y≤a := YY.2.2
  have ZZ := cap_bounds Z a a0.le
  have Z0 : 0≤z := ZZ.1
  have ZA : z≤a := ZZ.2.2
  have UU := cap_bounds Y 1 zero_le_one
  have U0 : 0≤u := UU.1
  have UB : u≤b := by rw [←hy]; exact UU.2.1
  have VV := cap_bounds Z b b0
  have V0 : 0≤v := VV.1
  have VB : v≤b := VV.2.2
  have V1 : v≤1 := by linarith
  have D₁ : |u-v|≤1 := abs_le.mpr ⟨by linarith,by linarith⟩
  have D₂ : |p-z|≤a := abs_le.mpr ⟨by linarith,by linarith⟩
  have D₃ : |x-y|≤a := abs_le.mpr ⟨by linarith,by linarith⟩
  have I₁ := shoulder_row_basic X zero_le_one UB VB
  have I₂ := shoulder_row_basic Y zero_le_one PA ZA
  have I₃ := shoulder_row_basic Z b0 XA YA
  dsimp only at I₁ I₂ I₃
  have j₁ : J₁≤p := by
    have H := mul_le_mul_of_nonneg_right D₁ P0
    dsimp [J₁,p] at *
    nlinarith only [I₁.2.2.1,H]
  -- Bound the first-row midpoint cap by 2p, using concavity at 0,1,M.
  let M := 1+(b-(u+v)/2)
  have M1 : 1≤M := by dsimp [M]; linarith only [UB,VB]
  have M2 : M≤2 := by dsimp [M]; linarith only [hb,U0,V0]
  have Cap := cap_divided_difference X 0 1 M zero_le_one M1
  rw [cap_at_zero] at Cap
  have Mp := mul_le_mul_of_nonneg_right M2 P0
  have Mp' : cap X M≤2*p := by dsimp [p] at *; nlinarith only [Cap,Mp]
  have H1e : H₁=a+M-cap X M := by
    dsimp [H₁,sharpRowStop,M]
    unfold cap
    rw [hx]
    ring
  have h₁ : a+1+(b-u)/2-2*p≤H₁ := by
    rw [H1e]; dsimp [M]; linarith only [Mp',VB]
  have h₂ : 1+a/2-p/2≤H₂ := by
    dsimp [H₂,p,z] at *
    linarith only [I₂.2.2.2.2.1,ZA]
  have h₃ : 1≤H₃ := by
    rw [←hz]; exact I₃.2.2.2.2.2
  have h₃' : b+a/2-p/2≤H₃ := by
    dsimp [H₃,x,y,p] at *
    linarith only [I₃.2.2.2.2.1,XP,YA]
  have d₂ : a/2-p/2≤a-(p+z)/2 := by linarith only [ZA]
  have d₃ : a/2-p/2≤a-(x+y)/2 := by linarith only [XP,YA]
  have t₂ := shoulder_normalized_tent (a:=a) (p:=p) a0 P0
    I₂.1 D₂ I₂.2.1 d₂ (show 0≤b-u by linarith only [UB])
    (by simpa only [hy] using I₂.2.2.2.1)
  have t₃ := shoulder_normalized_tent (a:=a) (p:=p) a0 P0
    I₃.1 D₃ I₃.2.1 d₃ (show 0≤1-v by linarith only [V1])
    (by simpa only [hz] using I₃.2.2.2.1)
  dsimp only at t₂ t₃
  let r₂:=J₂/a
  let r₃:=J₃/a
  have S₂ := sharp_row_stats Y a1 zero_le_one PA ZA
  dsimp only at S₂
  have JJ : J₂≤a*((u-y)/(1-a)) := by
    have H := mul_le_mul_of_nonneg_right D₂ S₂.1
    exact S₂.2.1.trans H
  have rr : r₂≤(u-y)/(1-a) := by
    dsimp [r₂]
    apply (div_le_iff₀ a0).2
    simpa only [mul_comm] using JJ
  have c₂ : (1-a)*r₂≤u-y := by
    have H := (le_div_iff₀ (sub_pos.mpr a1)).1 rr
    simpa only [mul_comm] using H
  have K := candidate_k_interval
  change 1769950275/10000000000≤exactK ∧ exactK≤1769950277/10000000000 at K
  have G := shoulder_slack_bound (a:=a) (b:=b) (K:=exactK) (p:=p) (y:=y) (u:=u)
     (r₂:=r₂) (r₃:=r₃) ha ha' (by linarith only [K.1]) (by linarith only [K.2])
     P0 YA j₁ h₁ (le_of_eq t₂.2.2.1.symm) h₂ c₂ t₂.2.2.2
     (le_of_eq t₃.2.2.1.symm) t₃.2.1 h₃
  dsimp only at G
  have R := sharp_rows_identification X Y Z hx hy hz
  dsimp only at R
  rw [R.1,R.2]
  exact ⟨G.1,G.2.1,G.2.2.1,G.2.2.2.1,G.2.2.2.2.1,sub_nonneg.mpr t₃.2.1,G.2.2.2.2.2⟩

#print axioms shoulder_actual_slacks
end
end SharpIntervals
