import MathProofs.CorrelationGapBlockEndpointFaceExposure
import MathProofs.CorrelationGapBlockFiniteMomentRankCert
namespace MathProofs.FiniteMomentCompression
open Finset
noncomputable section
set_option maxHeartbeats 600000
variable {α:Type*} [Fintype α] [DecidableEq α]

def signedResidual {k:ℕ}(c:α→ℝ)(φ:α→Fin k→ℝ)(y:Fin k→ℝ)(x:α)(s:Bool):ℝ:=
  (if s then c x else -c x)-dotMoment y (φ x)

/-- A signed dual certificate bounds a weighted L1 norm on a moment kernel.
If the bound is sharp, only coordinates where residuals may saturate survive. -/
theorem weighted_moment_dual {k:ℕ}(c:α→ℝ)(φ:α→Fin k→ℝ)(y:Fin k→ℝ)
    (S U:Finset α)(K:ℝ)(d:α→ℝ)
    (off:∀x,x∉S→ d x=0)(mom:∀j,∑x,d x*φ x j=0)
    (cert:∀x∈S,|signedResidual c φ y x (decide (0 ≤ d x))| ≤ K)
    (strict:∀x∈S,x∉U→ |signedResidual c φ y x (decide (0 ≤ d x))|<K):
    (∑x,c x*|d x|) ≤ K*∑x,|d x| ∧
    ((∑x,c x*|d x|)=K*∑x,|d x|→∀x,x∉U→ d x=0):=by
  have id(x:α):c x*|d x|-dotMoment y (φ x)*d x=signedResidual c φ y x (decide (0 ≤ d x))*d x:=by
    unfold signedResidual
    by_cases h:0 ≤ d x
    · simp [h,abs_of_nonneg h];ring
    · have H:d x ≤ 0:=le_of_not_ge h
      simp [h,abs_of_nonpos H];ring
  have B(x:α):c x*|d x|-dotMoment y (φ x)*d x ≤ K*|d x|:=by
    by_cases H:x∈S
    · rw [id]
      calc
        _ ≤ |signedResidual c φ y x (decide (0 ≤ d x))*d x|:=le_abs_self _
        _=|signedResidual c φ y x (decide (0 ≤ d x))| * |d x|:=abs_mul _ _
        _ ≤ K*|d x|:=mul_le_mul_of_nonneg_right (cert x H) (abs_nonneg _)
    · simp [off x H]
  have Z:∑x,d x*dotMoment y (φ x)=0:=by
    rw [expected_dot d φ y (fun _=>0) mom]
    simp [dotMoment]
  have T:=sum_le_sum (fun x (_:x∈(univ:Finset α))=>B x)
  simp_rw [mul_comm (dotMoment _ _) _,sum_sub_distrib,Z,sub_zero,←mul_sum] at T
  refine ⟨T,?_⟩
  intro E x hx
  by_contra nz
  have xs:x∈S:=by by_contra N;exact nz (off x N)
  have st:c x*|d x|-dotMoment y (φ x)*d x<K*|d x|:=by
    rw [id]
    calc
      _ ≤ |signedResidual c φ y x (decide (0 ≤ d x))*d x|:=le_abs_self _
      _=|signedResidual c φ y x (decide (0 ≤ d x))| * |d x|:=abs_mul _ _
      _<K*|d x|:=mul_lt_mul_of_pos_right (strict x xs hx) (abs_pos.mpr nz)
  have Q:=sum_lt_sum (fun i (_:i∈(univ:Finset α))=>B i) ⟨x,mem_univ _,st⟩
  simp_rw [mul_comm (dotMoment _ _) _,sum_sub_distrib,Z,sub_zero,←mul_sum] at Q
  exact (ne_of_lt Q) E

def twoSigns (x0 x1:α)(b:Bool)(x:α)(s:Bool):Prop:=
  (x=x0→s=true)∧(x=x1→s=b)

/-- Two robust sign subcubes suffice whenever the residuals are uniformly
bounded on all unconstrained signs. Orientation costs no generality. -/
theorem two_sign_dual {k:ℕ}(c:α→ℝ)(φ:α→Fin k→ℝ)(y:Bool→Fin k→ℝ)
    (S U:Finset α)(x0 x1:α)(K:ℝ)
    (cert:∀b x s,x∈S→twoSigns x0 x1 b x s→ |signedResidual c φ (y b) x s| ≤ K)
    (strict:∀b x s,x∈S→twoSigns x0 x1 b x s→ x∉U→ |signedResidual c φ (y b) x s|<K)
    (d:α→ℝ)(off:∀x,x∉S→ d x=0)(mom:∀j,∑x,d x*φ x j=0):
    (∑x,c x*|d x|) ≤ K*∑x,|d x| ∧
    ((∑x,c x*|d x|)=K*∑x,|d x|→∀x,x∉U→ d x=0):=by
  have oriented (f:α→ℝ)(h:0 ≤ f x0)(f0:∀x,x∉S→ f x=0)(fm:∀j,∑x,f x*φ x j=0):
      (∑x,c x*|f x|) ≤ K*∑x,|f x| ∧
      ((∑x,c x*|f x|)=K*∑x,|f x|→∀x,x∉U→ f x=0):=by
    let b:=decide (0 ≤ f x1)
    have V(x:α):twoSigns x0 x1 b x (decide (0 ≤ f x)):=by
      constructor
      · rintro rfl;simp [h]
      · rintro rfl;rfl
    exact weighted_moment_dual c φ (y b) S U K f f0 fm
      (fun x hx=>cert b x _ hx (V x)) (fun x hx hu=>strict b x _ hx (V x) hu)
  by_cases H:0 ≤ d x0
  · exact oriented d H off mom
  · have E:=oriented (fun x=>-d x) (by linarith:0 ≤ -d x0)
      (fun x hx=>by simp [off x hx]) (fun j=>by
        change (∑x,(-d x)*φ x j)=0
        calc
          _=∑x,-(d x*φ x j):=by apply sum_congr rfl;intro x _;ring
          _=-(∑x,d x*φ x j):=by rw [sum_neg_distrib]
          _=0:=by rw [mom j,neg_zero])
    refine ⟨by simpa only [abs_neg] using E.1,?_⟩
    intro eq x hx
    have Q:=E.2 (by simpa only [abs_neg] using eq) x hx
    simpa using Q

#print axioms weighted_moment_dual
#print axioms two_sign_dual
end
end MathProofs.FiniteMomentCompression
