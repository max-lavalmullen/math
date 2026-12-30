import MathProofs.DecisionStoppingGrandSharpCapFinal
import Mathlib.Probability.ProbabilityMassFunction.Basic
namespace DecisionStoppingGeneralPayoff
noncomputable section
open MeasureTheory Finset Set Filter
open scoped MeasureTheory ENNReal
variable {X H A : Type*} [Fintype X] [Fintype A] [Nonempty A]
variable [MeasurableSpace X] [MeasurableSingletonClass X]

theorem fiber_constant {H B:Type*} [MeasurableSpace H] [MeasurableSpace B]
    [MeasurableSingletonClass B] (h:X→H) (f:X→B)
    (fm:Measurable[MeasurableSpace.comap h inferInstance] f) {x y:X}
    (e:h x=h y):f x=f y:=by
  obtain ⟨s,_,hs⟩:=MeasurableSpace.measurableSet_comap.mp (fm (measurableSet_singleton (f x)))
  have hx:x∈h ⁻¹' s:=by rw [hs];simp
  have hy:y∈h ⁻¹' s:=by change h y∈s;rw [←e];exact hx
  rw [hs] at hy
  exact (Set.mem_singleton_iff.mp hy).symm

theorem finite_history_choice [MeasurableSpace H] [MeasurableSingletonClass H]
    (h:X→H) (g:A→X→ℝ)
    (gm:∀ a,Measurable[MeasurableSpace.comap h inferInstance] (g a)):
    ∃ plan:H→A,∀ x a,g a x≤g (plan (h x)) x:=by
  classical
  have Q:∀ z:H,∃ a:A,∀ x:X,h x=z→∀ b:A,g b x≤g a x:=by
    intro z
    by_cases E:∃ x:X,h x=z
    · obtain ⟨y,hy⟩:=E
      obtain ⟨a,_,ha⟩:=exists_max_image (univ:Finset A) (fun a=>g a y) univ_nonempty
      refine ⟨a,fun x hx b=>?_⟩
      have eq:h x=h y:=hx.trans hy.symm
      rw [fiber_constant h (g b) (gm b) eq,fiber_constant h (g a) (gm a) eq]
      exact ha b (mem_univ b)
    · exact ⟨Classical.choice inferInstance,fun x hx=>False.elim (E ⟨x,hx⟩)⟩
  choose p hp using Q
  exact ⟨p,fun x b=>hp (h x) x rfl b⟩

theorem finite_history_integral [Finite H] [MeasurableSpace H] [MeasurableSingletonClass H]
    (μ:Measure X) [IsFiniteMeasure μ] (h:X→H)
    (hm:MeasurableSpace.comap h inferInstance≤(inferInstance:MeasurableSpace X))
    (r:A→X→ℝ) (p:H→A):
    (∫ x,r (p (h x)) x ∂μ)=∫ x,μ[r (p (h x))|MeasurableSpace.comap h inferInstance] x ∂μ:=by
  classical
  let m:=MeasurableSpace.comap h (inferInstance:MeasurableSpace H)
  let b (a:A) (x:X):ℝ:=if p (h x)=a then 1 else 0
  have B (a:A):StronglyMeasurable[m] (b a):=by
    have S:MeasurableSet[m] {x:X|p (h x)=a}:=
      MeasurableSpace.measurableSet_comap.mpr ⟨{z:H|p z=a},(Set.toFinite _).measurableSet,rfl⟩
    exact (stronglyMeasurable_const.indicator S)
  have E (a:A):(∫ x,b a x*r a x ∂μ)=∫ x,b a x*μ[r a|m] x ∂μ:=by
    rw [←integral_condExp hm]
    exact integral_congr_ae (condExp_mul_of_stronglyMeasurable_left (B a) Integrable.of_finite Integrable.of_finite)
  have L:(fun x=>r (p (h x)) x)=(fun x=>∑ a,b a x*r a x):=by
    funext x
    simp [b]
  have R:(fun x=>μ[r (p (h x))|m] x)=(fun x=>∑ a,b a x*μ[r a|m] x):=by
    funext x
    simp [b]
  change (∫ x,r (p (h x)) x ∂μ) = ∫ x,μ[r (p (h x))|m] x ∂μ
  rw [L,R,integral_finset_sum _ (fun _ _=>Integrable.of_finite),integral_finset_sum _ (fun _ _=>Integrable.of_finite)]
  exact sum_congr rfl (fun a _=>E a)

#print axioms fiber_constant
#print axioms finite_history_choice
#print axioms finite_history_integral
end
end DecisionStoppingGeneralPayoff
