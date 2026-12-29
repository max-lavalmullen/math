import MathProofs.CorrelationGapDiffuseSureFiniteUniform
import MathProofs.CorrelationGapDiffuseSureQuadraticGap
namespace MathProofs.DiffuseTwoSure
noncomputable section
set_option maxHeartbeats 0

theorem quadratic_perturbation (c L t r:ℝ)(C:0 < c):
    L*t*r-c*r^2≤L^2*t^2/(4*c):=by
  have H:0≤(2*c*r-L*t)^2:=sq_nonneg _
  apply (le_div_iff₀ (show 0 < 4*c by positivity)).2
  nlinarith only [H]

theorem finite_correction_local_lipschitz (x d:ℝ)(P:0 < R3 x d):
    ∃L δ:ℝ,0≤L ∧ 0 < δ ∧
      ∀y z:ℝ, max |y-x| |z-d|<δ →
        |finiteCorrection y z-finiteCorrection x d|≤L*max |y-x| |z-d|:=by
  let F:ℝ×ℝ→ℝ:=fun w=>finiteCorrection w.1 w.2
  have H:ContDiffAt ℝ 1 F (x,d):=by
    unfold F finiteCorrection D2 D3 R2 R3
    fun_prop (disch := first | exact ne_of_gt P | positivity | norm_num)
  obtain ⟨L,U,HU,HL⟩:=H.exists_lipschitzOnWith
  obtain ⟨δ,D,E⟩:=Metric.mem_nhds_iff.mp HU
  refine ⟨(L:ℝ),δ,by positivity,D,?_⟩
  intro y z Y
  have Dist:dist (y,z) (x,d)=max |y-x| |z-d|:=by rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
  have K:(y,z)∈U:=E (by rw [Metric.mem_ball,Dist];exact Y)
  have J:(x,d)∈U:=mem_of_mem_nhds HU
  have I:=HL.dist_le_mul (x:= (y,z)) (y:=(x,d)) K J
  rw [Dist,Real.dist_eq] at I
  exact I

theorem main_local_perturbation_bound (l x d k a b c L:ℝ)
    (lo:lambdaLower < l)(hi:l < lambdaUpper)(root:objective l=0)
    (K:1≤k)(X:0≤x)(X1:x≤1)(D:0≤d)(D1:d≤1/2)
    (A:0≤a)(A1:a≤1)(B:0≤b)(B1:b≤1)(C:0≤c)(C1:c≤1)
    (L0:0≤L)
    (LC:|finiteCorrection x d-finiteCorrection (Xcrit l) (Bcrit l)|≤
      L*max |x-Xcrit l| |d-Bcrit l|):
    finiteDclosed k x d a b c/finiteRclosed k x d a≤
      l+(1/k)*finiteCorrection (Xcrit l) (Bcrit l)+
        (60200+L^2/(4*strongGap l))/k^2:=by
  let r:=max |x-Xcrit l| |d-Bcrit l|
  have RP:0≤r:=le_trans (abs_nonneg _) (le_max_left _ _)
  have R2:r^2≤(x-Xcrit l)^2+(d-Bcrit l)^2:=by
    unfold r
    rcases le_total |x-Xcrit l| |d-Bcrit l| with J|J
    · rw [max_eq_right J,sq_abs];nlinarith only [sq_nonneg (x-Xcrit l)]
    · rw [max_eq_left J,sq_abs];nlinarith only [sq_nonneg (d-Bcrit l)]
  have G:=strong_gap_bound l x d lo hi root X X1 D D1
  have GP:=strong_gap_positive l lo hi
  have G2:=mul_le_mul_of_nonneg_left R2 GP.le
  have T:0≤1/k:=by positivity
  have H:= (abs_le.mp (finite_uniform_second_order k x d a b c K X X1 D (by linarith) A A1 B B1 C C1)).2
  have F:=mul_le_mul_of_nonneg_right ((abs_le.mp LC).2) T
  have E:=quadratic_perturbation (strongGap l) L (1/k) r GP
  have Z: (60200+L^2/(4*strongGap l))/k^2=60200/k^2+L^2*(1/k)^2/(4*strongGap l):=by
    have K0:k≠0:=by positivity
    field_simp [K0,ne_of_gt GP] <;> ring
  rw [Z]
  nlinarith only [G,G2,H,F,E]

#print axioms quadratic_perturbation
#print axioms finite_correction_local_lipschitz
#print axioms main_local_perturbation_bound
end
end MathProofs.DiffuseTwoSure
