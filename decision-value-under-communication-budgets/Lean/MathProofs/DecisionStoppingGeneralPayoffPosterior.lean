import MathProofs.DecisionStoppingGeneralPayoffBound
import MathProofs.DecisionStoppingGeneralPayoffRegret
namespace DecisionStoppingGeneralPayoff
noncomputable section
open MeasureTheory Filter Finset
open scoped MeasureTheory
variable {Ω S A:Type*} {m₀:MeasurableSpace Ω} {μ:Measure Ω} [IsProbabilityMeasure μ]
variable [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]

def normalizedReward (loss:S→A→ℝ) (basis:S→Ω→ℝ) (a:A) (x:Ω):ℝ:=
  ∑ s,basis s x*(1-loss s a/(1-1/(Fintype.card S:ℝ)))

theorem basis_posterior (basis:S→Ω→ℝ) (BI:∀ s,Integrable (basis s) μ)
    (BN:∀ s,∀ᵐ x ∂μ,0 ≤ basis s x)
    (BT:∀ᵐ x ∂μ,(∑ s,basis s x)=1) (F:Filtration ℕ m₀) (i:ℕ):
    ∀ᵐ x ∂μ,(∀ s,0 ≤ μ[basis s|F i] x) ∧ (∑ s,μ[basis s|F i] x)=1:=by
  have N:∀ᵐ x ∂μ,∀ s,0 ≤ μ[basis s|F i] x:=ae_all_iff.mpr fun s=>condExp_nonneg (m:=F i) (BN s)
  have T:(fun x=>∑ s,basis s x)=ᵐ[μ] (fun _=>1):=BT
  have C:=condExp_congr_ae (m:=F i) T
  rw [condExp_const (F.le i)] at C
  have E:=condExp_finset_sum (μ:=μ) (s:=univ) (fun s _=>BI s) (F i)
  have Q:(fun x=>∑ s,μ[basis s|F i] x)=ᵐ[μ] fun _=>1:=by
    have Q1:(fun x=>∑ s,basis s x)=(∑ s,basis s):=by funext x;simp
    rw [Q1] at C
    convert E.symm.trans C using 1
    funext x; simp
  filter_upwards [N,Q] with x n q
  exact ⟨n,q⟩

theorem reward_posterior (loss:S→A→ℝ) (basis:S→Ω→ℝ) (BI:∀ s,Integrable (basis s) μ)
    (F:Filtration ℕ m₀) (i:ℕ) (a:A):
    μ[normalizedReward loss basis a|F i]=ᵐ[μ]
      fun x=>∑ s,μ[basis s|F i] x*(1-loss s a/(1-1/(Fintype.card S:ℝ))) :=by
  let k (s:S):ℝ:=1-loss s a/(1-1/(Fintype.card S:ℝ))
  have E:=condExp_finset_sum (μ:=μ) (s:=univ) (f:=fun s=>k s • basis s)
    (fun s _=>(BI s).const_mul (k s)) (F i)
  have Q:∀ᵐ x ∂μ,∀ s,μ[k s • basis s|F i] x=k s*μ[basis s|F i] x:=by
    apply ae_all_iff.mpr
    intro s
    exact condExp_smul (k s) (basis s) (F i)
  have R:(normalizedReward loss basis a)=(∑ s,k s • basis s):=by
    funext x;unfold normalizedReward
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,k]
    apply sum_congr rfl;intro s _;ring
  rw [R]
  filter_upwards [E,Q] with x e q
  rw [e]
  simp only [Finset.sum_apply]
  apply sum_congr rfl;intro s _
  rw [q s];unfold k;ring

theorem normalized_process_real_menu (loss:S→A→ℝ) (basis:S→Ω→ℝ)
    (BI:∀ s,Integrable (basis s) μ) (BN:∀ s,∀ᵐ x ∂μ,0 ≤ basis s x)
    (BT:∀ᵐ x ∂μ,(∑ s,basis s x)=1)
    (L:∀ s a,0 ≤ loss s a ∧ loss s a ≤ 1) (Oracle:∀ s,∃ a,loss s a=0)
    (HC:2 ≤ Fintype.card S) (F:Filtration ℕ m₀) (i:ℕ):
    ∀ᵐ x ∂μ,∃ a:A,0 ≤ μ[normalizedReward loss basis a|F i] x:=by
  have E:∀ᵐ x ∂μ,∀ a,μ[normalizedReward loss basis a|F i] x=
      ∑ s,μ[basis s|F i] x*(1-loss s a/(1-1/(Fintype.card S:ℝ))) :=
    ae_all_iff.mpr (reward_posterior loss basis BI F i)
  filter_upwards [basis_posterior basis BI BN BT F i,E] with x B Q
  obtain ⟨_,_,a,ha⟩:=posterior_normalized_menu (fun s=>μ[basis s|F i] x) loss B.1 B.2 L Oracle HC
  exact ⟨a,(Q a).symm ▸ ha⟩

#print axioms normalized_process_real_menu
end
end DecisionStoppingGeneralPayoff
