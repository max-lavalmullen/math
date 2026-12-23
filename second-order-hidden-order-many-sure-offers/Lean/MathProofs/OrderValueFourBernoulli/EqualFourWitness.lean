import MathProofs.OrderValueFourBernoulli.EqualFourCandidate
import MathProofs.OrderValueRareFamily
namespace OrderValue
open Filter Topology
noncomputable section

def eq4BernW (p t : ℝ) : ℝ := max t (1+(1-p)*t)

theorem eq4BernW_zero : eq4BernW 0 = eq4A := by
  funext t
  unfold eq4BernW eq4A
  rw [max_eq_right (by linarith)]
  ring

theorem eq4BernW_nonneg (p t : ℝ) (ht : 0≤t) : 0≤eq4BernW p t := ht.trans (le_max_left _ _)
theorem eq4D_nonneg (t : ℝ) (ht : 0≤t) : 0≤eq4D t := (by norm_num : (0:ℝ)≤1).trans (le_max_left _ _)

theorem eq4_rare_mu (p : ℝ) (hp : 0<p) (hp1 : p≤1) :
  mu (rare 1 p (by norm_num) hp hp1)=1 := by
  unfold rare
  rw [(two_calc _ _ _ 0 _ _ _ _).1]
  field_simp [hp.ne']

theorem eq4_rare_stop (p t : ℝ) (hp : 0<p) (hp1 : p≤1) (ht : 0≤t) :
    stop (rare 1 p (by norm_num) hp hp1) t=eq4BernW p t := by
  unfold rare
  rw [(two_calc _ _ _ t _ _ _ _).2,max_eq_right ht]
  unfold eq4BernW
  have E : p*(1/p)=1 := by field_simp [hp.ne']
  rcases le_total (1/p) t with h|h
  · rw [max_eq_right h,max_eq_left (by nlinarith only [mul_le_mul_of_nonneg_left h hp.le,E])]
    ring
  · rw [max_eq_left h,max_eq_right (by nlinarith only [mul_le_mul_of_nonneg_left h hp.le,E])]
    linarith only [E]

theorem eq4_counter_mu : mu counterZ=1 := by simp [counterZ,mu]
theorem eq4_counter_stop (t : ℝ) : stop counterZ t=eq4D t := by simp [counterZ,stop,eq4D]

theorem eq4_finite_payoffs (e p q : ℝ)
  (he : 0<e) (he1 : e≤1) (hp : 0<p) (hp1 : p≤1) (hq : 0<q) (hq1 : q≤1) :
  h4F (stop (rare 1 e (by norm_num) he he1)) (stop (rare 1 p (by norm_num) hp hp1))
      (stop (rare 1 q (by norm_num) hq hq1)) (stop counterZ)=
      h4F (eq4BernW e) (eq4BernW p) (eq4BernW q) eq4D ∧
  r4F (stop (rare 1 e (by norm_num) he he1)) (stop (rare 1 p (by norm_num) hp hp1))
      (stop (rare 1 q (by norm_num) hq hq1)) (stop counterZ)=
      r4F (eq4BernW e) (eq4BernW p) (eq4BernW q) eq4D := by
  apply four_panel_matches
  · exact eq4_rare_stop e 0 he he1 le_rfl
  · exact eq4_rare_stop p 0 hp hp1 le_rfl
  · exact eq4_rare_stop q 0 hq hq1 le_rfl
  · exact eq4_counter_stop 0
  · intro j; exact eq4_rare_stop e _ he he1 (fourPanel_nonneg _ _ _ (eq4BernW_nonneg p) (eq4BernW_nonneg q) eq4D_nonneg j)
  · intro j; exact eq4_rare_stop p _ hp hp1 (fourPanel_nonneg _ _ _ (eq4BernW_nonneg e) (eq4BernW_nonneg q) eq4D_nonneg j)
  · intro j; exact eq4_rare_stop q _ hq hq1 (fourPanel_nonneg _ _ _ (eq4BernW_nonneg e) (eq4BernW_nonneg p) eq4D_nonneg j)
  · intro j; exact eq4_counter_stop _

def eq4E (i : ℕ) : ℝ := 1/((i:ℝ)+1)
theorem eq4E_pos (i : ℕ) : 0<eq4E i := by unfold eq4E; positivity
theorem eq4E_le (i : ℕ) : eq4E i≤1 := by unfold eq4E; exact (div_le_one (by positivity)).2 (by linarith only [Nat.cast_nonneg (α := ℝ) i])

theorem eq4_family_limits (p q : ℝ) :
  Tendsto (fun i => h4F (eq4BernW (eq4E i)) (eq4BernW p) (eq4BernW q) eq4D) atTop
    (𝓝 (h4F eq4A (eq4BernW p) (eq4BernW q) eq4D)) ∧
  Tendsto (fun i => r4F (eq4BernW (eq4E i)) (eq4BernW p) (eq4BernW q) eq4D) atTop
    (𝓝 (r4F eq4A (eq4BernW p) (eq4BernW q) eq4D)) := by
  have E : Tendsto eq4E atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have H : Continuous (fun e => h4F (eq4BernW e) (eq4BernW p) (eq4BernW q) eq4D) := by
    unfold h4F hF avgF pairF eq4BernW eq4D
    fun_prop
  have R : Continuous (fun e => r4F (eq4BernW e) (eq4BernW p) (eq4BernW q) eq4D) := by
    unfold r4F pairF eq4BernW eq4D
    fun_prop
  have HH := (H.continuousAt (x:=0)).tendsto.comp E
  have RR := (R.continuousAt (x:=0)).tendsto.comp E
  rw [eq4BernW_zero] at HH RR
  exact ⟨HH,RR⟩

theorem eq4_candidate_rational_bounds :
    (1732050807:ℝ)/1000000000≤Real.sqrt 3 ∧ Real.sqrt 3≤(1732050808:ℝ)/1000000000 := by
  let r:=Real.sqrt (3:ℝ)
  have hr : r^2=3 := Real.sq_sqrt (by norm_num)
  have r0 : 0≤r := Real.sqrt_nonneg _
  constructor
  · by_contra! h
    nlinarith only [hr,r0,h,mul_nonneg r0 (show 0≤(1732050807:ℝ)/1000000000-r by linarith)]
  · by_contra! h
    nlinarith only [hr,r0,h,mul_nonneg r0 (show 0≤r-(1732050808:ℝ)/1000000000 by linarith)]

theorem eq4_candidate_p_bounds : 0<eq4P (Real.sqrt 3) ∧ eq4P (Real.sqrt 3)≤1 := by
  unfold eq4P
  constructor <;> linarith only [eq4_candidate_rational_bounds.1,eq4_candidate_rational_bounds.2]
theorem eq4_candidate_q_bounds : 0<eq4Q (Real.sqrt 3) ∧ eq4Q (Real.sqrt 3)≤1 := by
  unfold eq4Q
  constructor <;> linarith only [eq4_candidate_rational_bounds.1,eq4_candidate_rational_bounds.2]

def eq4LawE (i : ℕ) : Law 2 := rare 1 (eq4E i) (by norm_num) (eq4E_pos i) (eq4E_le i)
def eq4LawP : Law 2 := rare 1 (eq4P (Real.sqrt 3)) (by norm_num) eq4_candidate_p_bounds.1 eq4_candidate_p_bounds.2
def eq4LawQ : Law 2 := rare 1 (eq4Q (Real.sqrt 3)) (by norm_num) eq4_candidate_q_bounds.1 eq4_candidate_q_bounds.2

theorem eq4_witness_means (i : ℕ) :
    mu (eq4LawE i)=1 ∧ mu eq4LawP=1 ∧ mu eq4LawQ=1 ∧ mu counterZ=1 :=
  ⟨eq4_rare_mu _ _ _,eq4_rare_mu _ _ _,eq4_rare_mu _ _ _,eq4_counter_mu⟩

theorem eq4_witness_limit :
    Tendsto (fun i => h4F (stop (eq4LawE i)) (stop eq4LawP) (stop eq4LawQ) (stop counterZ)/
      r4F (stop (eq4LawE i)) (stop eq4LawP) (stop eq4LawQ) (stop counterZ))
      atTop (𝓝 ((816+100*Real.sqrt 3)/1019)) := by
  let r:=Real.sqrt (3:ℝ)
  have hr : r^2=3 := Real.sq_sqrt (by norm_num)
  have h := eq4_family_limits (eq4P r) (eq4Q r)
  have H : ∀ i, h4F (stop (eq4LawE i)) (stop eq4LawP) (stop eq4LawQ) (stop counterZ)=
      h4F (eq4BernW (eq4E i)) (eq4BernW (eq4P r)) (eq4BernW (eq4Q r)) eq4D :=
    fun i => (eq4_finite_payoffs _ _ _ (eq4E_pos i) (eq4E_le i) eq4_candidate_p_bounds.1 eq4_candidate_p_bounds.2 eq4_candidate_q_bounds.1 eq4_candidate_q_bounds.2).1
  have R : ∀ i, r4F (stop (eq4LawE i)) (stop eq4LawP) (stop eq4LawQ) (stop counterZ)=
      r4F (eq4BernW (eq4E i)) (eq4BernW (eq4P r)) (eq4BernW (eq4Q r)) eq4D :=
    fun i => (eq4_finite_payoffs _ _ _ (eq4E_pos i) (eq4E_le i) eq4_candidate_p_bounds.1 eq4_candidate_p_bounds.2 eq4_candidate_q_bounds.1 eq4_candidate_q_bounds.2).2
  have hv := equal_four_candidate_payoffs r hr eq4_candidate_rational_bounds.1 eq4_candidate_rational_bounds.2
  have hvH : h4F eq4A (eq4BernW (eq4P r)) (eq4BernW (eq4Q r)) eq4D=4/3+r/3 := hv.1
  have hvR : r4F eq4A (eq4BernW (eq4P r)) (eq4BernW (eq4Q r)) eq4D=19/12+2*r/9 := hv.2
  have pos : 0<19/12+2*r/9 := by linarith only [eq4_candidate_rational_bounds.1]
  have HT := h.1
  have RT := h.2
  rw [hvH] at HT
  rw [hvR] at RT
  have T := HT.div RT pos.ne'
  have ratio : (4/3+r/3)/(19/12+2*r/9)=(816+100*r)/1019 := by
    apply (div_eq_iff pos.ne').2
    nlinarith only [hr]
  rw [ratio] at T
  simpa only [H,R] using T

#print axioms eq4_rare_mu
#print axioms eq4_rare_stop
#print axioms eq4_finite_payoffs
#print axioms eq4_family_limits
#print axioms eq4_witness_means
#print axioms eq4_witness_limit
end
end OrderValue
