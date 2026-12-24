import MathProofs.OrderValueKnotMixture
import MathProofs.OrderValueLinearPanelCompression
namespace OrderValue
open Finset MeasureTheory
noncomputable section

/-- Above the last continuation cutoff, the first moment in excess of the
cutoff may be moved into a constant escaped mean. -/
theorem cap_atom_identity (x K t:ℝ)(ht:t≤K):
    max x t=max (min x K) t+max (x-K) 0:=by
  rcases le_or_gt x K with h|h
  · rw [min_eq_left h,max_eq_right (sub_nonpos.mpr h),add_zero]
  · rw [min_eq_right h.le,max_eq_left ht,max_eq_left (sub_nonneg.mpr h.le),max_eq_left (ht.trans h.le)]
    ring

def capKnotLaw {n:ℕ}(X:Law n)(K:ℝ)(K0:0≤K):Law n where
  p:=X.p
  x:=fun i=>min (X.x i) K
  pp:=X.pp
  xp:=fun i=>le_min (X.xp i) K0
  mass:=X.mass

def capKnotEscape {n:ℕ}(X:Law n)(K:ℝ):ℝ:=∑ i,X.p i*max (X.x i-K) 0

theorem capKnotEscape_nonneg {n:ℕ}(X:Law n)(K:ℝ):0≤capKnotEscape X K:=by
  exact sum_nonneg fun i _=>mul_nonneg (X.pp i) (le_max_right _ _)

theorem capKnotLaw_stage_eq {n:ℕ}(X:Law n)(K:ℝ)(K0:0≤K)(t:ℝ)(ht:t≤K):
    stop X t=stop (capKnotLaw X K K0) t+capKnotEscape X K:=by
  unfold stop capKnotEscape
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  change X.p i*max (X.x i) t=X.p i*max (min (X.x i) K) t+X.p i*max (X.x i-K) 0
  rw [cap_atom_identity _ _ _ ht,mul_add]

/-- Every finite collection of continuation thresholds can be matched on
its own knots, with one constant escaped mean; the remaining atoms lie
in the fixed capped interval. Exact matching, not asymptotic approximation. -/
theorem finite_compact_knot_match {n m:ℕ}(X:Law m)(g:Fin (n+1)→ℝ)
    (hg:Monotone g)(g0:g 0=0):
    ∃ (w:Fin (n+1)→ℝ)(z:ℝ), (∀ i,0≤w i) ∧ (∑ i,w i)=1 ∧
      0≤z ∧ z=stop X (g (Fin.last n))-g (Fin.last n) ∧
      ∀ j,stop X (g j)=z+∑ i,w i*max (g i) (g j):=by
  let K:=g (Fin.last n)
  have K0:0≤K:=by rw [←g0];exact hg (Fin.zero_le _)
  let Y:=capKnotLaw X K K0
  obtain ⟨w,wp,wm,H⟩:=finite_law_on_knots Y g hg g0 (fun i=>min_le_right _ _)
  let z:=capKnotEscape X K
  have E:∀ j,stop X (g j)=z+∑ i,w i*max (g i) (g j):=by
    intro j
    rw [capKnotLaw_stage_eq X K K0 (g j) (hg (Fin.le_last _)),←H j]
    change (∑ i,w i*max (g i) (g j))+z=z+_
    ring
  refine ⟨w,z,wp,wm,capKnotEscape_nonneg _ _,?_,E⟩
  have T:=E (Fin.last n)
  have S:(∑ i,w i*max (g i) K)=K:=by
    calc
      _=∑ i,w i*K:=sum_congr rfl fun i _=>by rw [max_eq_right (hg (Fin.le_last _))]
      _=K:=by rw [←sum_mul,wm,one_mul]
  change stop X K=z+∑ i,w i*max (g i) K at T
  rw [S] at T
  linarith only [T]

theorem integral_compact_knot_match {Ω:Type*}[MeasurableSpace Ω](P:Measure Ω)[IsProbabilityMeasure P]
    (X:Ω→ℝ)(hx:Measurable X)(ix:Integrable X P)(nx:∀ w,0≤X w)
    {n:ℕ}(g:Fin (n+1)→ℝ)(hg:Monotone g)(g0:g 0=0):
    ∃ (w:Fin (n+1)→ℝ)(z:ℝ), (∀ i,0≤w i) ∧ (∑ i,w i)=1 ∧
      0≤z ∧ z=integralStage P X (g (Fin.last n))-g (Fin.last n) ∧
      ∀ j,integralStage P X (g j)=z+∑ i,w i*max (g i) (g j):=by
  obtain ⟨Y,_,H⟩:=integral_stage_exact_linear_panel P X hx ix nx g
  obtain ⟨w,z,wp,wm,zp,zv,E⟩:=finite_compact_knot_match Y g hg g0
  refine ⟨w,z,wp,wm,zp,by rw [←H];exact zv,?_⟩
  intro j
  rw [←H j]
  exact E j

/-- If no payoff lies strictly between two cutoffs, the secant slope
is exactly the mass of atoms at or below the left cutoff. -/
theorem knot_secant_mass {n:ℕ}(X:Law n)(x y:ℝ)(hxy:x<y)
    (gap:∀ i,X.x i≤x ∨ y≤X.x i):
    (stop X y-stop X x)/(y-x)=∑ i,if X.x i≤x then X.p i else 0:=by
  have E:stop X y-stop X x=(∑ i,if X.x i≤x then X.p i else 0)*(y-x):=by
    unfold stop
    rw [←sum_sub_distrib,sum_mul]
    apply sum_congr rfl
    intro i _
    rcases gap i with h|h
    · rw [if_pos h,max_eq_right h,max_eq_right (h.trans hxy.le)]
      ring
    · have h':¬X.x i≤x:=by linarith only [h,hxy]
      rw [if_neg h',max_eq_left h,max_eq_left (hxy.le.trans h)]
      ring
  rw [E]
  field_simp [ne_of_gt (sub_pos.mpr hxy)]

/-- Stable secants on positive-width gaps: bounded endpoint errors yield
bounded perturbations of cumulative masses. -/
theorem secant_close_of_endpoint_errors (F G:ℝ→ℝ)(x y e K:ℝ)
    (hxy:x<y)(ep:0≤e)(Kp:0≤K)
    (hx:|F x-G x|≤K*e)(hy:|F y-G y|≤K*e):
    |(F y-F x)/(y-x)-(G y-G x)/(y-x)|≤2*K*e/(y-x):=by
  have E:(F y-F x)/(y-x)-(G y-G x)/(y-x)=((F y-G y)-(F x-G x))/(y-x):=by ring
  rw [E,abs_div,abs_of_pos (sub_pos.mpr hxy)]
  apply div_le_div_of_nonneg_right _ (sub_pos.mpr hxy).le
  calc
    |(F y-G y)-(F x-G x)|≤|F y-G y|+|F x-G x|:=by simpa only [sub_zero,zero_sub,abs_neg] using abs_sub_le (F y-G y) 0 (F x-G x)
    _≤2*K*e:=by linarith only [hx,hy]

#print axioms finite_compact_knot_match
#print axioms integral_compact_knot_match
#print axioms knot_secant_mass
#print axioms secant_close_of_endpoint_errors
end
end OrderValue
