import MathProofs.OrderValueManySure.ManySureRecurrence
import MathProofs.OrderValueTwoSure.TwoSureStage
namespace ManySure
open OrderValue
noncomputable section

theorem finite_rate {m n p : ℕ} (X : Law n) (Y : Law p) (mx : mu X=1) (my : mu Y=1) :
    ((m:ℝ)+1)*(1-hidden m (stop X) (stop Y) (stop X 1-1) (stop Y 1-1) /
      revealed m (stop X) (stop Y) (stop X 1-1) (stop Y 1-1))≤c := by
  let x := stop X 1-1
  let y := stop Y 1-1
  let K := stop X (1+y)-(1+y)+ (stop Y (1+x)-(1+x))
  have x0 : 0≤x := by dsimp [x]; linarith [stop_ge_mu X 1,mx]
  have y0 : 0≤y := by dsimp [y]; linarith [stop_ge_mu Y 1,my]
  have x1 : x≤1 := by dsimp [x]; linarith [stop_le_mean_plus X 1 (by norm_num),mx]
  have y1 : y≤1 := by dsimp [y]; linarith [stop_le_mean_plus Y 1 (by norm_num),my]
  have ka : k x y≤stop X (1+y)-(1+y) := by
    unfold k raw
    apply max_le
    · linarith [stop_ge_level X (1+y)]
    · have h := TwoSureSharp.stop_lower_line X mx (1+y) (by linarith)
      change 1+x*(1+y)≤stop X (1+y) at h
      nlinarith
  have kb : k y x≤stop Y (1+x)-(1+x) := by
    unfold k raw
    apply max_le
    · linarith [stop_ge_level Y (1+x)]
    · have h := TwoSureSharp.stop_lower_line Y my (1+x) (by linarith)
      change 1+y*(1+x)≤stop Y (1+x) at h
      nlinarith
  exact uniform_rate m (stop X) (stop Y) x y K x0 y0 x1 y1
    (TwoSureSharp.stop_lip_right X) (TwoSureSharp.stop_lip_right Y)
    (by dsimp [K]; ring) (by dsimp [K]; linarith)

#print axioms finite_rate
end
end ManySure
