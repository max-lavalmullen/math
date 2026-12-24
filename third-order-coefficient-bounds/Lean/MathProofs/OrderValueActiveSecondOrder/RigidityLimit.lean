import MathProofs.OrderValueActiveSecondOrder.UpperLimit
import MathProofs.OrderValueActiveSecondOrder.CrossingRigidity
namespace OrderValue
namespace HeterogeneousSure
open Filter Topology
noncomputable section

/-- The finite penalty gives actual convergence of the normalized first
crossing for any sequence achieving the second-order constant. -/
theorem crossing_rigidity_limit (z v δ:ℕ→ℝ)(K b:ℝ)
    (hz:Tendsto z atTop atTop)(hδ:Tendsto δ atTop (𝓝 (2*b/5)))
    (h:∀ᶠ n in atTop, (v n-b)^2≤72*K*(δ n*((5/2)*((z n)^2+1)*((z n)^2+2)/(z n)^4+90*K/(z n))-b)):
    Tendsto v atTop (𝓝 b):=by
  have Z:Tendsto (fun n=>(z n)⁻¹) atTop (𝓝 (0:ℝ)):=tendsto_inv_atTop_zero.comp hz
  have Z2:Tendsto (fun n=>((z n)⁻¹)^2) atTop (𝓝 (0:ℝ)):=by simpa using Z.pow 2
  have D:Tendsto (fun n=>(1+((z n)⁻¹)^2)*(1+2*((z n)⁻¹)^2)) atTop (𝓝 (1:ℝ)):=by
    convert (tendsto_const_nhds.add Z2).mul (tendsto_const_nhds.add (tendsto_const_nhds.mul Z2)) using 1 <;> norm_num
  have W:Tendsto (fun n=>(5/2)*((z n)^2+1)*((z n)^2+2)/(z n)^4+90*K/(z n)) atTop (𝓝 (5/2:ℝ)):=by
    have E:Tendsto (fun n=>(5/2:ℝ)*((1+((z n)⁻¹)^2)*(1+2*((z n)⁻¹)^2))+90*K*(z n)⁻¹) atTop (𝓝 (5/2:ℝ)):=by
      convert (tendsto_const_nhds.mul D).add (tendsto_const_nhds.mul Z) using 1 <;> norm_num
    apply E.congr'
    filter_upwards [hz.eventually (eventually_gt_atTop (0:ℝ))] with n hn
    field_simp [hn.ne'] <;> ring
  have R:Tendsto (fun n=>72*K*(δ n*((5/2)*((z n)^2+1)*((z n)^2+2)/(z n)^4+90*K/(z n))-b)) atTop (𝓝 (0:ℝ)):=by
    convert tendsto_const_nhds.mul ((hδ.mul W).sub tendsto_const_nhds) using 1
    ring
  apply Metric.tendsto_nhds.2
  intro ε hp
  have ep:0<ε^2:=by positivity
  filter_upwards [h,R.eventually_lt_const ep] with n H I
  rw [Real.dist_eq]
  by_contra! contra
  have A:ε^2≤|(v n-b)|^2:=by nlinarith only [contra,abs_nonneg (v n-b),hp,mul_nonneg (sub_nonneg.mpr contra) (show 0≤|(v n-b)|+ε by positivity)]
  rw [sq_abs] at A
  linarith only [A,H,I]

/-- The nonnegative normalized base excess vanishes whenever the scaled
loss approaches 2/5. This is a first-order, not second-order, condition. -/
theorem excess_ratio_limit (m l q:ℕ→ℝ)(hm:Tendsto m atTop atTop)
    (hl:Tendsto l atTop (𝓝 (2/5:ℝ)))
    (hq:∀ᶠ n in atTop,0≤q n ∧ q n≤(m n)^2/(((m n+1)*(m n+2))*l n)-5/2):
    Tendsto q atTop (𝓝 0):=by
  have Z:Tendsto (fun n=>(m n)⁻¹) atTop (𝓝 (0:ℝ)):=tendsto_inv_atTop_zero.comp hm
  have D:Tendsto (fun n=>(1+(m n)⁻¹)*(1+2*(m n)⁻¹)*l n) atTop (𝓝 (2/5:ℝ)):=by
    convert ((tendsto_const_nhds.add Z).mul (tendsto_const_nhds.add (tendsto_const_nhds.mul Z))).mul hl using 1 <;> norm_num
  have R:Tendsto (fun n=>(m n)^2/(((m n+1)*(m n+2))*l n)-5/2) atTop (𝓝 (0:ℝ)):=by
    have H:Tendsto (fun n=>1/((1+(m n)⁻¹)*(1+2*(m n)⁻¹)*l n)-5/2) atTop (𝓝 (0:ℝ)):=by
      convert (tendsto_const_nhds.div D (by norm_num : (2/5:ℝ)≠0)).sub tendsto_const_nhds using 1 <;> norm_num
    apply H.congr'
    filter_upwards [hm.eventually (eventually_gt_atTop (0:ℝ)),hl.eventually_const_lt (by norm_num: (0:ℝ)<2/5)] with n hn hln
    field_simp [hn.ne',hln.ne'] <;> ring
  apply Metric.tendsto_nhds.2
  intro ε hp
  filter_upwards [hq,R.eventually_lt_const hp] with n H I
  rw [Real.dist_eq,sub_zero,abs_of_nonneg H.1]
  exact H.2.trans_lt I

/-- Deterministic-price and capped-moment deviations normalized by the
mean are bounded by the relative base excess. -/
theorem normalized_price_bounds (d e μ B C A T:ℝ)(dp:0<d)(en:0≤e)
    (mud:d≤μ)(muhi:μ≤d+2*e)(Blo:2*d≤B)(Bhi:B≤2*d+2*e)
    (Clo:3*d≤C)(Chi:C≤3*d+2*e)(An:0≤A)(Ah:A≤4*e)(Tn:0≤T)(Th:T≤4*e):
    |B/μ-2|≤4*(e/d) ∧ |C/μ-3|≤6*(e/d) ∧ A/μ≤4*(e/d) ∧ T/μ≤4*(e/d):=by
  have μp:0<μ:=dp.trans_le mud
  have E:e/μ≤e/d:=div_le_div_of_nonneg_left en dp mud
  have Bq:|B/μ-2|≤4*(e/μ):=by
    rw [abs_le]
    constructor
    · apply (mul_le_mul_right μp).mp
      have E1: (-(4*(e/μ)))*μ=-(4*e):=by field_simp <;> ring
      have E2: (B/μ-2)*μ=B-2*μ:=by field_simp <;> ring
      rw [E1,E2]
      linarith only [Blo,muhi]
    · apply (mul_le_mul_right μp).mp
      field_simp
      linarith only [Bhi,mud,en]
  have Cq:|C/μ-3|≤6*(e/μ):=by
    rw [abs_le]
    constructor
    · apply (mul_le_mul_right μp).mp
      have E1: (-(6*(e/μ)))*μ=-(6*e):=by field_simp <;> ring
      have E2: (C/μ-3)*μ=C-3*μ:=by field_simp <;> ring
      rw [E1,E2]
      linarith only [Clo,muhi]
    · apply (mul_le_mul_right μp).mp
      field_simp
      linarith only [Chi,mud,en]
  have Aq:A/μ≤4*(e/μ):=by
    rw [←mul_div_assoc]
    exact div_le_div_of_nonneg_right Ah μp.le
  have Tq:T/μ≤4*(e/μ):=by
    rw [←mul_div_assoc]
    exact div_le_div_of_nonneg_right Th μp.le
  exact ⟨Bq.trans (mul_le_mul_of_nonneg_left E (by norm_num)),Cq.trans (mul_le_mul_of_nonneg_left E (by norm_num)),Aq.trans (mul_le_mul_of_nonneg_left E (by norm_num)),Tq.trans (mul_le_mul_of_nonneg_left E (by norm_num))⟩

/-- A real sequence whose distance from a constant is eventually
controlled by a vanishing scalar converges to that constant. -/
theorem dominated_absolute_limit (f q:ℕ→ℝ)(a C:ℝ)(hq:Tendsto q atTop (𝓝 0))
    (H:∀ᶠ n in atTop,|f n-a|≤C*q n):Tendsto f atTop (𝓝 a):=by
  have W:Tendsto (fun n=>C*q n) atTop (𝓝 (0:ℝ)):=by simpa using tendsto_const_nhds.mul hq
  apply Metric.tendsto_nhds.2
  intro ε hp
  filter_upwards [H,W.eventually_lt_const hp] with n A B
  rw [Real.dist_eq]
  exact A.trans_lt B

/-- The uniform finite structural bounds imply all four normalized
convergences simultaneously, for arbitrary sequences of panels. -/
theorem normalized_price_sequences (d e μ B C A T:ℕ→ℝ)
    (he:Tendsto (fun n=>e n/d n) atTop (𝓝 0))
    (H:∀ᶠ n in atTop,0<d n ∧ 0≤e n ∧ d n≤μ n ∧ μ n≤d n+2*e n ∧
      2*d n≤B n ∧ B n≤2*d n+2*e n ∧ 3*d n≤C n ∧ C n≤3*d n+2*e n ∧
      0≤A n ∧ A n≤4*e n ∧ 0≤T n ∧ T n≤4*e n):
    Tendsto (fun n=>B n/μ n) atTop (𝓝 2) ∧ Tendsto (fun n=>C n/μ n) atTop (𝓝 3) ∧
      Tendsto (fun n=>A n/μ n) atTop (𝓝 0) ∧ Tendsto (fun n=>T n/μ n) atTop (𝓝 0):=by
  have W:∀ᶠ n in atTop,|B n/μ n-2|≤4*(e n/d n) ∧ |C n/μ n-3|≤6*(e n/d n) ∧
      |A n/μ n-0|≤4*(e n/d n) ∧ |T n/μ n-0|≤4*(e n/d n):=by
    filter_upwards [H] with n Hn
    obtain ⟨dp,en,mud,muhi,Blo,Bhi,Clo,Chi,An,Ah,Tn,Th⟩:=Hn
    have X:=normalized_price_bounds (d n) (e n) (μ n) (B n) (C n) (A n) (T n) dp en mud muhi Blo Bhi Clo Chi An Ah Tn Th
    have μp:0<μ n:=dp.trans_le mud
    simpa only [sub_zero,abs_of_nonneg (div_nonneg An μp.le),abs_of_nonneg (div_nonneg Tn μp.le)] using X
  exact ⟨dominated_absolute_limit _ _ 2 4 he (W.mono fun _ h=>h.1),
    dominated_absolute_limit _ _ 3 6 he (W.mono fun _ h=>h.2.1),
    dominated_absolute_limit _ _ 0 4 he (W.mono fun _ h=>h.2.2.1),
    dominated_absolute_limit _ _ 0 4 he (W.mono fun _ h=>h.2.2.2)⟩

#print axioms dominated_absolute_limit
#print axioms normalized_price_sequences
#print axioms excess_ratio_limit
#print axioms normalized_price_bounds
#print axioms crossing_rigidity_limit
end
end HeterogeneousSure
end OrderValue
