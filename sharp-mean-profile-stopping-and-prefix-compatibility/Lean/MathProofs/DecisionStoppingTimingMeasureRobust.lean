import MathProofs.DecisionStoppingTimingMeasureOperational
import MathProofs.DecisionStoppingTimingMeasureProjectComposition
namespace DecisionStoppingTiming.MeasureCoupling
open MeasureTheory Set Filter Finset
open scoped MeasureTheory ENNReal
noncomputable section
universe u
variable {A:ℕ→Type u} [∀ k,MeasurableSpace (A k)]
open DecisionStoppingTiming.Horizon

theorem prefixOverlap_finite (a₀ a₁:∀ k,Measure (A k))
    (p:ℝ≥0∞) (P:p≠⊤) (E:∀ k,a₀ k univ=p) (n:ℕ):prefixOverlap a₀ a₁ n≠⊤:=by
  induction n with
  | zero =>
    change overlap (a₀ 0) (a₁ 0)≠⊤
    exact ne_top_of_le_ne_top P (by rw [←E 0];exact overlap_le_left _ _)
  | succ n ih =>
    change min (prefixOverlap a₀ a₁ n) (overlap (a₀ (n+1)) (a₁ (n+1)))≠⊤
    exact ne_top_of_le_ne_top ih (min_le_left _ _)

theorem measurable_prefix_benchmark (a₀ a₁:∀ k,Measure (A k))
    (p:ℝ≥0∞) (P:p≠⊤) (E:∀ k,a₀ k univ=p) (c:ℕ→ℝ)
    (CM:∀ k,c k≤c (k+1)) (bval:ℝ)
    (B:∀ k,1-(overlap (a₀ k) (a₁ k)).toReal-c k≤bval):
    ∀ k,1-2*(prefixOverlap a₀ a₁ k).toReal≤2*bval-1+2*c k:=by
  intro k
  induction k with
  | zero =>
    change 1-2*(overlap (a₀ 0) (a₁ 0)).toReal≤2*bval-1+2*c 0
    linarith only [B 0]
  | succ k ih =>
    change 1-2*(min (prefixOverlap a₀ a₁ k) (overlap (a₀ (k+1)) (a₁ (k+1)))).toReal≤_
    rw [ENNReal.toReal_min (prefixOverlap_finite a₀ a₁ p P E k)
      (ne_top_of_le_ne_top P (by rw [←E (k+1)];exact overlap_le_left _ _))]
    rcases le_total (prefixOverlap a₀ a₁ k).toReal (overlap (a₀ (k+1)) (a₁ (k+1))).toReal with H|H
    · rw [min_eq_left H];linarith only [ih,CM k]
    · rw [min_eq_right H];linarith only [B (k+1)]

/-- End-to-end finite-horizon robust upper bound for arbitrary measurable
signal alphabets. A single family of joint state measures realizes all
marginals and all prefix projections. The payoff is the actual integrated
classification reward less cumulative acquisition cost. -/
theorem measurable_robust_upper (a₀ a₁:∀ k,Measure (A k)) (p₀ p₁:ℝ≥0∞)
    (P₀:p₀≠⊤) (P₁:p₁≠⊤) (E₀:∀ k,a₀ k Set.univ=p₀) (E₁:∀ k,a₁ k Set.univ=p₁)
    (T:p₀+p₁=1) (n:ℕ) (c:ℕ→ℝ) (C:∀ k,0≤c k) (C0:c 0=0)
    (CM:∀ k,c k≤c (k+1)) (bval:ℝ)
    (B:∀ k,1-(overlap (a₀ k) (a₁ k)).toReal-c k≤bval):
    ∃ j₀ j₁:∀ k,Measure (History A k),j₀ 0=a₀ 0 ∧ j₁ 0=a₁ 0 ∧
      (∀ k,Joint (j₀ k) (a₀ (k+1)) (j₀ (k+1))) ∧
      (∀ k,Joint (j₁ k) (a₁ (k+1)) (j₁ (k+1))) ∧
      (∀ k,j₀ k Set.univ=p₀) ∧ (∀ k,j₁ k Set.univ=p₁) ∧
      ∀ u v:ℕ→History A n→ℝ,
        (∀ k,StronglyMeasurable[(prefixFiltration (A:=A) n) k] (u k)) →
        (∀ k,StronglyMeasurable[(prefixFiltration (A:=A) n) k] (v k)) →
        (∀ k,Integrable (u k) (j₀ n+j₁ n)) → (∀ k,Integrable (v k) (j₀ n+j₁ n)) →
        (∀ k,∀ᵐ x ∂(j₀ n+j₁ n),0≤u k x ∧ 0≤v k x ∧ u k x+v k x≤1) →
        (∀ k,∀ᵐ x ∂(j₀ n+j₁ n),(∑ i ∈ range (k+1),(u i x+v i x))≤1) →
        (∀ᵐ x ∂(j₀ n+j₁ n),(∑ i ∈ range (n+1),(u i x+v i x))=1) →
        actualNet (j₀ n) (j₁ n) u v c n-bval≤costVectorBound (fun k=>2*c k) n/2:=by
  obtain ⟨j₀,j₁,I₀,I₁,J₀,J₁,M₀,M₁,V⟩:=coherent_measurable_family a₀ a₁ p₀ p₁ P₀ P₁ E₀ E₁
  haveI : IsFiniteMeasure (j₀ n):=⟨by rw [M₀];exact lt_top_iff_ne_top.mpr P₀⟩
  haveI : IsFiniteMeasure (j₁ n):=⟨by rw [M₁];exact lt_top_iff_ne_top.mpr P₁⟩
  have MT:(j₀ n+j₁ n) Set.univ=1:=by rw [Measure.add_apply,M₀,M₁,T]
  let F:=prefixFiltration (A:=A) n
  let f:∀ k,History A n→History A (min k n):=fun k=>finiteProjection n k
  have FM:∀ k,Measurable (f k):=fun k=>project_measurable n (min k n) (min_le_right k n)
  have FE:∀ k,F k=MeasurableSpace.comap (f k) inferInstance:=fun k=>rfl
  obtain ⟨Z,S,ZB,ZE,ZM⟩:=posterior_process (j₀ n) (j₁ n) MT f FM F FE
  have EP(k:ℕ):Z k=ᵐ[j₀ n+j₁ n] (fun x=>|(j₀ n+j₁ n)[posteriorSign (j₀ n) (j₁ n)|F k] x|):=by
    have A:=posteriorSign_projection (j₀ n) (j₁ n) (f k) (FM k)
    rw [←FE k] at A
    filter_upwards [ZE k,A] with x H Q
    exact H.trans (congrArg abs Q)
  have BV (k:ℕ):(∫ x,Z k x ∂(j₀ n+j₁ n))≤2*bval-1+2*c k:=by
    rw [ZM k]
    have Q₀:(j₀ n).map (f k)=j₀ (min k n):=project_preserves j₀ a₀ J₀ n (min k n) (min_le_right k n)
    have Q₁:(j₁ n).map (f k)=j₁ (min k n):=project_preserves j₁ a₁ J₁ n (min k n) (min_le_right k n)
    rw [Q₀,Q₁,V]
    have L:=measurable_prefix_benchmark a₀ a₁ p₀ P₀ E₀ c CM bval B (min k n)
    have MON:Monotone c:=monotone_nat_of_le_succ CM
    linarith only [L,MON (min_le_left k n)]
  refine ⟨j₀,j₁,I₀,I₁,J₀,J₁,M₀,M₁,?_⟩
  intro u v UA VA UI VI UB WS WT
  exact actual_policy_upper (j₀ n) (j₁ n) MT F Z S ZB EP u v UA VA UI VI UB WS n WT c C C0 CM bval BV

#print axioms measurable_prefix_benchmark
#print axioms measurable_robust_upper
end
end DecisionStoppingTiming.MeasureCoupling
