import MathProofs.DecisionNoisyFeedbackGeneralAsymptotic
namespace DecisionNoisyFeedback
open Filter Topology
noncomputable section

theorem two_choose_cast (n:ℕ) (H:1≤n) :
    2*(n.choose 2:ℝ)=(n:ℝ)*((n:ℝ)-1) := by
  cases n with
  | zero=>omega
  | succ n=>
    have E:=Nat.succ_mul_choose_eq n 1
    simp only [Nat.choose_one_right] at E
    have F:((n+1:ℕ):ℝ)*(n:ℝ)=((n+1).choose 2:ℝ)*2:=by exact_mod_cast E
    push_cast at F ⊢
    linarith

theorem general_limit (a b:ℝ) (A:0≤a) (A':a≤1) (B:0≤b) (B':b≤1)
    (H:1≤a+b) : Tendsto (fun n:ℕ=>generalValue a b n) atTop (𝓝 (1/2+continuousScore a b)) := by
  let K:=continuousScore a b
  have inv : Tendsto (fun n:ℕ=>(1:ℝ)/(n:ℝ)) atTop (𝓝 0):=tendsto_one_div_atTop_nhds_zero_nat
  have inv2 : Tendsto (fun n:ℕ=>(1:ℝ)/(n:ℝ)^2) atTop (𝓝 0):=by
    have e:=inv.pow 2
    simp only [zero_pow (by decide:2≠0),div_pow,one_pow] at e
    exact e
  have squeeze : Tendsto (fun n:ℕ=>K-maxGeneralScore a b n/(n:ℝ)^2) atTop (𝓝 0) := by
    apply squeeze_zero' _ _ inv2
    · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
      have P:0<(n:ℝ)^2:=by positivity
      have E:0<(n:ℝ):=by exact_mod_cast (show 0<n by omega)
      have U: maxGeneralScore a b n ≤ (n:ℝ)^2*K:=(maxGeneralScore_approx a b A A' B B' H n).2
      rw [sub_nonneg,div_le_iff₀ (by positivity:0<(n:ℝ)^2)]
      linarith
    · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
      have E:0<(n:ℝ):=by exact_mod_cast (show 0<n by omega)
      have L:(n:ℝ)^2*K-1 ≤ maxGeneralScore a b n:=(maxGeneralScore_approx a b A A' B B' H n).1
      apply (le_div_iff₀ (by positivity:0<(n:ℝ)^2)).2
      field_simp [E.ne']
      nlinarith
  have normScore : Tendsto (fun n:ℕ=>maxGeneralScore a b n/(n:ℝ)^2) atTop (𝓝 K) := by
    have D:=tendsto_const_nhds.sub squeeze (f:=fun _=>K)
    simpa using D
  have den : Tendsto (fun n:ℕ=>1-(1:ℝ)/(n:ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x:=1) |>.sub inv)
  have val := (normScore.div den one_ne_zero).const_add (1/2:ℝ)
  have V : (fun n:ℕ=>(1/2:ℝ)+maxGeneralScore a b n/(n:ℝ)^2/(1-1/(n:ℝ))) =ᶠ[atTop] fun n=>generalValue a b n := by
    filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
    unfold generalValue
    have E:1<(n:ℝ):=by exact_mod_cast (show 1<n by omega)
    have P:0<(n.choose 2:ℝ):=by exact_mod_cast Nat.choose_pos hn
    have C:=two_choose_cast n (by omega)
    have F: (n:ℝ)≠0:=by linarith
    have G:1-1/(n:ℝ)≠0:=by
      intro hh
      have := (div_eq_iff F).mp (show 1/(n:ℝ)=1 by linarith)
      linarith
    rw [add_div]
    have J:(n.choose 2:ℝ)/(2*(n.choose 2:ℝ))=1/2:=by field_simp [P.ne'] <;> ring
    rw [J,C]
    congr 1
    have F':(n:ℝ)-1≠0:=by linarith
    rw [show (1:ℝ)-1/(n:ℝ)=((n:ℝ)-1)/(n:ℝ) by field_simp [F]]
    field_simp [F,F'] <;> ring
  simpa [K] using val.congr' V

theorem fixedTV_limits (d a b:ℝ) (D:0<d) (D':d≤1)
    (A:0≤a) (A':a≤1) (B:0≤b) (B':b≤1) (H:a+b=1+d) :
    3/4+d^2/(4*(1+d))≤1/2+continuousScore a b ∧
    1/2+continuousScore a b≤3/4+d/8 := by
  have L:d ≤ min a b:=le_min (by linarith) (by linarith)
  have U:min a b ≤ (1+d)/2:=by
    have h1:=min_le_left a b
    have h2:=min_le_right a b
    linarith
  have P:0 < min a b:=D.trans_le L
  have E: a+b-1=d:=by linarith
  unfold continuousScore
  rw [E]
  constructor
  · have M:0<4*(1+d):=by positivity
    have N:0<8*min a b:=by positivity
    have J : d^2/(4*(1+d))≤d^2/(8*min a b) := by
      apply div_le_div_of_nonneg_left (sq_nonneg d) N
      linarith
    linarith
  · have J:d^2/(8*min a b)≤d/8:=by
      apply (div_le_iff₀ (by positivity:0<8*min a b)).2
      nlinarith [mul_le_mul_of_nonneg_left L D.le]
    linarith

theorem fixedTV_attainment (d:ℝ) (D:0<d) (D':d≤1) :
    1/2+continuousScore ((1+d)/2) ((1+d)/2)=3/4+d^2/(4*(1+d)) ∧
    1/2+continuousScore 1 d=3/4+d/8 := by
  constructor
  · unfold continuousScore
    rw [min_self]
    field_simp [show 1+d≠0 by linarith]
    <;> ring
  · unfold continuousScore
    rw [min_eq_right D']
    field_simp [D.ne']
    <;> ring

#print axioms two_choose_cast
#print axioms general_limit
#print axioms fixedTV_limits
#print axioms fixedTV_attainment
end
end DecisionNoisyFeedback
