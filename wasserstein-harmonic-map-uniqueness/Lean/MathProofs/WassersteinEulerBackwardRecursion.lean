import MathProofs.WassersteinEulerMeshWeakError
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! The backward test family retains compact support and uniformly
bounded derivatives as the number of Euler steps increases. -/
open Set Function
open scoped ContDiff Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 1600000
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def backwardEulerIterate (V : ℕ → E → E) (h : ℕ → ℝ) (n : ℕ) (f : E → ℝ) :
    ℕ → E → ℝ
  | 0 => f
  | k+1 => fun z ↦ backwardEulerIterate V h n f k
      (z+h (n-(k+1)) • V (n-(k+1)) z)

def backwardEulerTest (V : ℕ → E → E) (h : ℕ → ℝ) (n : ℕ) (f : E → ℝ)
    (i : ℕ) : E → ℝ := backwardEulerIterate V h n f (n-i)

theorem backward_euler_test_step (V : ℕ → E → E) (h : ℕ → ℝ) (n : ℕ) (f : E → ℝ)
    {i : ℕ} (hi : i < n) :
    backwardEulerTest V h n f i =
      (backwardEulerTest V h n f (i+1)) ∘ (fun z ↦ z+h i • V i z) := by
  unfold backwardEulerTest
  have e : n-i = (n-(i+1))+1 := by omega
  have e' : n-((n-(i+1))+1) = i := by omega
  conv_lhs => rw [e,backwardEulerIterate,e']
  rfl

theorem euler_pullback_exponential_recursion {A B L H h s : ℝ}
    (A0 : 0 ≤ A) (B0 : 0 ≤ B) (L0 : 0 ≤ L) (H0 : 0 ≤ H) (h0 : 0 ≤ h) (s0 : 0 ≤ s) :
    A*Real.exp (L*s)*(1+h*L) ≤ A*Real.exp (L*(s+h)) ∧
      (Real.exp (2*L*s)*(B+A*H*s))*(1+h*L)^2+A*Real.exp (L*s)*h*H ≤
        Real.exp (2*L*(s+h))*(B+A*H*(s+h)) := by
  have eh : 1+h*L ≤ Real.exp (L*h) := by
    have N := Real.add_one_le_exp (L*h)
    nlinarith only [N]
  have p : 0 ≤ 1+h*L := by positivity
  have Ls : 0 ≤ L*s := by positivity
  have M : A*Real.exp (L*s)*(1+h*L) ≤ A*Real.exp (L*(s+h)) := by
    calc
      _ ≤ A*Real.exp (L*s)*Real.exp (L*h) :=
        mul_le_mul_of_nonneg_left eh (by positivity)
      _ = _ := by rw [mul_assoc,← Real.exp_add]; congr 1; ring_nf
  refine ⟨M,?_⟩
  have eh2 : (1+h*L)^2 ≤ Real.exp (2*L*h) := by
    refine (pow_le_pow_left₀ p eh 2).trans_eq ?_
    rw [pow_two,← Real.exp_add]
    congr 1
    ring
  have part : (Real.exp (2*L*s)*(B+A*H*s))*(1+h*L)^2 ≤
      Real.exp (2*L*(s+h))*(B+A*H*s) := by
    calc
      _ ≤ (Real.exp (2*L*s)*(B+A*H*s))*Real.exp (2*L*h) :=
        mul_le_mul_of_nonneg_left eh2 (by positivity)
      _ = _ := by
        rw [mul_right_comm,← Real.exp_add]
        congr 1
        ring_nf
  have part' : A*Real.exp (L*s)*h*H ≤ Real.exp (2*L*(s+h))*(A*H*h) := by
    have ex : Real.exp (L*s) ≤ Real.exp (2*L*(s+h)) :=
      Real.exp_le_exp.mpr (by nlinarith [mul_nonneg L0 h0])
    calc
      _ = Real.exp (L*s)*(A*H*h) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ex (by positivity)
  exact (add_le_add part part').trans_eq (by ring)

theorem backward_euler_tests_uniform_jets
    (V : ℕ → E → E) (h : ℕ → ℝ) (n : ℕ) (f : E → ℝ)
    (fs : ContDiff ℝ 2 f) (fc : HasCompactSupport f)
    {A B L H : ℝ} (A0 : 0 ≤ A) (B0 : 0 ≤ B) (L0 : 0 ≤ L) (H0 : 0 ≤ H)
    (hA : ∀ x, ‖fderiv ℝ f x‖ ≤ A)
    (hB : ∀ x y, ‖fderiv ℝ f y-fderiv ℝ f x‖ ≤ B*‖y-x‖)
    (hh : ∀ i < n, 0 ≤ h i)
    (Vs : ∀ i < n, ContDiff ℝ 2 (V i))
    (Vc : ∀ i < n, HasCompactSupport (V i))
    (hL : ∀ i < n, ∀ x, ‖fderiv ℝ (V i) x‖ ≤ L)
    (hH : ∀ i < n, ∀ x y, ‖fderiv ℝ (V i) y-fderiv ℝ (V i) x‖ ≤ H*‖y-x‖)
    (t : ℕ → ℝ) (ht : ∀ i < n, t (i+1)-t i = h i)
    (T : ℝ) (T0 : 0 ≤ T) (hT : ∀ i ≤ n, t n-t i ≤ T) :
    let g := backwardEulerTest V h n f
    ∀ i ≤ n,
      ContDiff ℝ 2 (g i) ∧ HasCompactSupport (g i) ∧
      (∀ x, ‖fderiv ℝ (g i) x‖ ≤ A*Real.exp (L*T)) ∧
      ∀ x y, ‖fderiv ℝ (g i) y-fderiv ℝ (g i) x‖ ≤
        (Real.exp (2*L*T)*(B+A*H*T))*‖y-x‖ := by
  intro g
  let R (i : ℕ) := t n-t i
  have mm {i j : ℕ} (ij : i ≤ j) (jn : j ≤ n) : t i ≤ t j := by
    induction j,ij using Nat.le_induction with
    | base => exact le_rfl
    | succ j ij ih =>
      have hj : j < n := jn
      exact (ih (Nat.le_of_succ_le jn)).trans (sub_nonneg.mp ((ht j hj) ▸ (hh j hj)))
  have r0 {i : ℕ} (hi : i ≤ n) : 0 ≤ R i := sub_nonneg.mpr (mm hi le_rfl)
  have est (k : ℕ) (hk : k ≤ n) :
      let i := n-k
      ContDiff ℝ 2 (g i) ∧ HasCompactSupport (g i) ∧
        (∀ x, ‖fderiv ℝ (g i) x‖ ≤ A*Real.exp (L*R i)) ∧
        ∀ x y, ‖fderiv ℝ (g i) y-fderiv ℝ (g i) x‖ ≤
          (Real.exp (2*L*R i)*(B+A*H*R i))*‖y-x‖ := by
    induction k with
    | zero =>
      have e : g n = f := by simp [g,backwardEulerTest,backwardEulerIterate]
      simpa only [Nat.sub_zero,e,R,sub_self,mul_zero,Real.exp_zero,add_zero,one_mul,mul_one] using
        (show ContDiff ℝ 2 f ∧ HasCompactSupport f ∧
          (∀ x, ‖fderiv ℝ f x‖ ≤ A) ∧
          (∀ x y, ‖fderiv ℝ f y-fderiv ℝ f x‖ ≤ B*‖y-x‖) from ⟨fs,fc,hA,hB⟩)
    | succ k ih =>
      let i := n-(k+1)
      have hi : i < n := by dsimp [i]; omega
      have eq : n-k = i+1 := by dsimp [i]; omega
      obtain ⟨qs,qc,qA,qB⟩ := ih (by omega)
      simp only [eq] at qs qc qA qB
      have gr : g i = (g (i+1)) ∘ (fun z ↦ z+h i • V i z) :=
        backward_euler_test_step V h n f hi
      have rr : 0 ≤ R (i+1) := r0 hi
      obtain ⟨qs',qa,qb⟩ := euler_pullback_test_jets qs (Vs i hi) (hh i hi) qA qB
        (by positivity : 0 ≤ Real.exp (2*L*R (i+1))*(B+A*H*R (i+1))) (hL i hi) (hH i hi)
      have z0 : ∀ z ∉ tsupport (V i), z+h i • V i z = z := by
        intro z hz
        have e : V i z = 0 := by
          by_contra h'
          exact hz (subset_closure h')
        simp [e]
      have cG := compact_support_pullback_identity_off qc (Vc i hi) z0
      have E0 : R (i+1)+h i = R i := by unfold R; rw [← ht i hi]; ring
      have C := euler_pullback_exponential_recursion A0 B0 L0 H0 (hh i hi) (r0 hi)
      rw [E0] at C
      change ContDiff ℝ 2 (g i) ∧ HasCompactSupport (g i) ∧ _ 
      rw [gr]
      exact ⟨qs',cG,fun x ↦ (qa x).trans C.1,fun x y ↦ (qb x y).trans
        (mul_le_mul_of_nonneg_right C.2 (norm_nonneg _))⟩
  intro i hi
  have Q := est (n-i) (Nat.sub_le _ _)
  have e : n-(n-i) = i := by omega
  simp only [e] at Q
  obtain ⟨gS,gC,gA,gB⟩ := Q
  refine ⟨gS,gC,fun x ↦ (gA x).trans ?_,fun x y ↦ (gB x y).trans ?_⟩
  · exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hT _ hi) L0)) A0
  · apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    have V0 : 0 ≤ B+A*H*R i := add_nonneg B0 (mul_nonneg (mul_nonneg A0 H0) (r0 hi))
    exact mul_le_mul
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hT _ hi) (by positivity)))
      (add_le_add_left (mul_le_mul_of_nonneg_left (hT _ hi) (by positivity)) _) V0 (by positivity)

#print axioms backward_euler_test_step
#print axioms euler_pullback_exponential_recursion
#print axioms backward_euler_tests_uniform_jets
end
end WassersteinHarmonicMapUniqueness
