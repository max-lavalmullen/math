import MathProofs.DecisionDispatchBiasedWeightedRegion
namespace DecisionDispatch
open Finset Filter Topology
noncomputable section
variable {I J:Type} [Fintype I] [Fintype J]
/-- Exact dual certificate for arbitrary selected posterior submeasures.
No assumption of deterministic signals: rows may split the same state. -/
theorem persuasion_affine_charge (u t:I→ℝ) (w:J→I→ℝ) (q A D:J→ℝ)
    (δ:ℝ) (f:ℝ→ℝ)
    (wn:∀ j i,0≤w j i) (row:∀ i,(∑ j,w j i)≤u i)
    (mean:∀ j,q j*(∑ i,w j i)=∑ i,w j i*t i)
    (fn:∀ i,0 ≤ f (t i)) (dom:∀ j i,A j*t i+D j-δ≤f (t i)):
    (∑ j,(∑ i,w j i)*(A j*q j+D j-δ))≤∑ i,u i*f (t i):=by
  have E (j:J):(∑ i,w j i)*(A j*q j+D j-δ)=∑ i,w j i*(A j*t i+D j-δ):=by
    calc
      _=A j*(∑ i,w j i*t i)+(∑ i,w j i)*(D j-δ):=by rw [←mean];ring
      _=_:=by rw [mul_sum,sum_mul,←sum_add_distrib];apply sum_congr rfl;intro i _;ring
  simp_rw [E]
  calc
    _≤∑ j,∑ i,w j i*f (t i):=sum_le_sum fun j _=>sum_le_sum fun i _=>mul_le_mul_of_nonneg_left (dom j i) (wn j i)
    _=∑ i,(∑ j,w j i)*f (t i):=by rw [sum_comm];simp_rw [sum_mul]
    _≤_:=sum_le_sum fun i _=>mul_le_mul_of_nonneg_right (row i) (fn i)

def persuasionPriceTest (d c C:ℝ) (x:ℝ):ℝ:=if |x| < c then 0 else (1+d*x)/C

theorem persuasion_price_test (p d c:ℝ) (hp:0<p) (hp1:p<1)
    (lo:-1/(1-p)≤d) (hi:d≤1/p) (x:ℝ) (xl:-p≤x) (xu:x≤1-p):
    0≤1+d*x ∧ 1+d*x≤1+|d|:=by
  have N:0≤1+d*x:=by
    by_cases H:0≤d
    · have L:=mul_le_mul_of_nonneg_left xl H
      have K: d*p≤1:=(le_div_iff₀ hp).mp hi
      nlinarith
    · have L:=mul_le_mul_of_nonpos_left xu (le_of_lt (lt_of_not_ge H))
      have K: -1≤d*(1-p):=(div_le_iff₀ (sub_pos.mpr hp1)).mp lo
      linarith
  have X:|x|≤1:=abs_le.mpr ⟨by linarith,by linarith⟩
  have U:d*x≤|d|:=calc
    _≤|d*x|:=le_abs_self _
    _=|d| *|x| :=abs_mul _ _
    _≤|d|:=by nlinarith [abs_nonneg d]
  exact ⟨N,by linarith⟩

/-- One common localized spectral price bounds any finite collection of
posterior affine demands. The affine minorants may be chosen independently
for each posterior but use a single signed price d. -/
theorem persuasion_joint_odd_eventual_upper (p:ℝ) (hp:0<p) (hp1:p<1) (s:ℕ)
    (d c δ ε:ℝ) (hc:0 < c) (he:0 < ε)
    (lo:-1/(1-p)≤d) (hi:d≤1/p) (A D:J→ℝ)
    (dom:∀ j x,-p≤x → x≤1-p → A j*x+D j≤x^(2*(s+1))*(1+d*x))
    (small:∀ j x,|x| < c → A j*x+D j≤δ) (δn:0≤δ):
    ∀ᶠ n:ℕ in atTop,∀ (Ω:Type) [Fintype Ω] (μ:Ω→ℝ) (F:Ω→Fin n→Bool)
      (mn:∀ i,0≤μ i) (ms:∑ i,μ i=1)
      (M:biasedMarginal p μ F (2*(s+1)+1)) (w:J→Ω→ℝ) (q:J→ℝ)
      (wn:∀ j i,0≤w j i) (row:∀ i,∑ j,w j i≤μ i)
      (mean:∀ j,q j*(∑ i,w j i)=∑ i,w j i*centeredFraction p (F i)),
      (n:ℝ)^(s+1)*(∑ j,(∑ i,w j i)*(A j*q j+D j-δ))≤
        ((s+1).factorial:ℝ)*(p*(1-p))^(s+1)+ε*(1+|d|):=by
  let C:ℝ:=1+|d|
  have CP:0<C:=by unfold C;positivity
  let g:=persuasionPriceTest d c C
  filter_upwards [biased_weighted_region_eventual p hp hp1 s true c ε hc he,
    eventually_gt_atTop (0:ℕ)] with n R hn
  intro Ω _ μ F mn ms M w q wn row mean
  obtain ⟨z,t,zn,tl,tu,zb,bal,approx⟩:=R Ω μ F mn ms (by simpa using M)
  have gn (x:ℝ) (xl:-p≤x) (xu:x≤1-p):0 ≤ g x:=by
    unfold g persuasionPriceTest
    split
    · exact le_rfl
    · exact div_nonneg (persuasion_price_test p d c hp hp1 lo hi x xl xu).1 CP.le
  have gu (x:ℝ) (xl:-p≤x) (xu:x≤1-p):g x≤1:=by
    unfold g persuasionPriceTest
    split
    · norm_num
    · exact (div_le_iff₀ CP).mpr (by simpa [C] using (persuasion_price_test p d c hp hp1 lo hi x xl xu).2)
  have g0 (x:ℝ) (h:|x| < c):g x=0:=by simp [g,persuasionPriceTest,h]
  have GB:∀ x,-p≤x → x≤1-p → |g x|≤1:=fun x xl xu=>by rw [abs_of_nonneg (gn x xl xu)];exact gu x xl xu
  have U:∀ i,C*g (t i)≤1+d*t i:=by
    intro i
    unfold g persuasionPriceTest
    split
    · rw [mul_zero];exact (persuasion_price_test p d c hp hp1 lo hi (t i) (tl i) (tu i)).1
    · field_simp [CP.ne']
  have Z:C*(∑ i,z i*g (t i))≤((s+1).factorial:ℝ)*(p*(1-p))^(s+1):=by
    calc
      _=∑ i,z i*(C*g (t i)):=by rw [mul_sum];apply sum_congr rfl;intro i _;ring
      _≤∑ i,z i*(1+d*t i):=sum_le_sum fun i _=>mul_le_mul_of_nonneg_left (U i) (zn i)
      _=∑ i,z i:=by
        simp_rw [mul_add,mul_one,show ∀ i,z i*(d*t i)=d*(z i*t i) from fun _=>by ring,sum_add_distrib,←mul_sum,bal rfl,mul_zero,add_zero]
      _≤_:=zb
  have E: (n:ℝ)^(s+1)*(∑ i,μ i*(centeredFraction p (F i))^(2*(s+1))*g (centeredFraction p (F i)))≤
      (∑ i,z i*g (t i))+ε:=by linarith [(abs_le.mp (approx g g0 GB)).2]
  let t0(i:Ω):ℝ:=centeredFraction p (F i)
  let f(x:ℝ):ℝ:=C*(x^(2*(s+1))*g x)
  have bx(i:Ω): -p≤t0 i ∧ t0 i≤1-p:=centered_fraction_bounds p (F i) (by simpa using hn)
  have fn(i:Ω):0 ≤ f (t0 i):=by
    unfold f
    exact mul_nonneg CP.le (mul_nonneg (by rw [pow_mul];positivity) (gn _ (bx i).1 (bx i).2))
  have DF:∀ j i,A j*t0 i+D j-δ≤f (t0 i):=by
    intro j i
    unfold f g persuasionPriceTest
    split
    next h => rw [mul_zero,mul_zero];linarith [small j (t0 i) h]
    next h =>
      have H:=dom j (t0 i) (bx i).1 (bx i).2
      have R:C*(t0 i^(2*(s+1))*((1+d*t0 i)/C))=t0 i^(2*(s+1))*(1+d*t0 i):=by field_simp [CP.ne']
      rw [R];linarith
  have Q:=persuasion_affine_charge μ t0 w q A D δ f wn row mean fn DF
  have T:=mul_le_mul_of_nonneg_left Q (show 0≤(n:ℝ)^(s+1) by positivity)
  have EQ:(∑ i,μ i*f (t0 i))=C*(∑ i,μ i*(t0 i)^(2*(s+1))*g (t0 i)):=by
    rw [mul_sum];apply sum_congr rfl;intro i _;unfold f;ring
  rw [EQ] at T
  change (n:ℝ)^(s+1)*(∑ i,μ i*(t0 i)^(2*(s+1))*g (t0 i))≤_ at E
  have L:=mul_le_mul_of_nonneg_left E CP.le
  calc
    _≤C*((n:ℝ)^(s+1)*(∑ i,μ i*(t0 i)^(2*(s+1))*g (t0 i))):=by simpa [mul_left_comm] using T
    _≤_:=by unfold C at *;nlinarith [L,Z]
#print axioms persuasion_affine_charge
#print axioms persuasion_price_test
#print axioms persuasion_joint_odd_eventual_upper
end
end DecisionDispatch
