import MathProofs.OrderValueHeterogeneousSure.Prune
import MathProofs.OrderValueHeterogeneousSure.ActualModel
namespace OrderValue
namespace HeterogeneousSure
open Finset MeasureTheory
noncomputable section

theorem finite_stage_shape {k:ℕ}(X:Law k):StageShape (stop X):=by
  have E:stop X 0=mu X:=by
    unfold stop mu
    apply sum_congr rfl
    intro i hi
    rw [max_eq_left (X.xp i)]
  refine ⟨stop_mono X,stop_ge_level X,?_,?_,?_⟩
  · rw [E];exact mu_nonneg X
  · intro t ht;rw [E]; exact stop_le_mean_plus X t ht
  · intro a b ha hab;rw [E];exact put_scale X a b ha hab

theorem integrable_stage_shape {Ω:Type*}[MeasurableSpace Ω]
    (P:Measure Ω)[IsProbabilityMeasure P](X:Ω→ℝ)(hx:Measurable X)
    (ix:Integrable X P)(px:∀ᵐ w ∂P,0≤X w):StageShape (integralStage P X):=by
  let F:=integralStage P X
  have panel (a b:ℝ):∃ L:Law 3,mu L=F 0 ∧ stop L a=F a ∧ stop L b=F b:=by
    obtain ⟨L,hM,h⟩:=integral_stage_exact_linear_panel_ae P X hx ix px (![a,b]:Fin 2→ℝ)
    exact ⟨L,hM,by simpa using h 0,by simpa using h 1⟩
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro a b le
    obtain ⟨L,_,A,B⟩:=panel a b
    change F a≤F b
    rw [←A,←B]
    exact stop_mono L le
  · intro t
    obtain ⟨L,_,A,_⟩:=panel t t
    change t≤F t
    rw [←A]
    exact stop_ge_level L t
  · obtain ⟨L,M,_,_⟩:=panel 0 0
    change 0≤F 0
    rw [←M]; exact mu_nonneg L
  · intro t ht
    obtain ⟨L,M,A,_⟩:=panel t t
    change F t≤F 0+t
    rw [←A,←M];exact stop_le_mean_plus L t ht
  · intro a b ha hab
    obtain ⟨L,M,A,C⟩:=panel a b
    change b*(F a-F 0)≤a*(F b-F 0)
    rw [←M,←A,←C];exact put_scale L a b ha hab

theorem heterogeneous_one_random_bound {n:ℕ}(F:ℝ→ℝ)(hF:StageShape F)
    (c:Fin n→NNReal)(x b:Fin n)(bx:b≠x)(bounds:∀ i, i≠x→(c i:ℝ)≤(c b:ℝ)):
    24*revealedOrder (oneRandomStages F c x)≤25*hiddenOrder (oneRandomStages F c x):=by
  let U:=((Finset.univ:Finset (Fin n)).erase x).erase b
  have xu:x∉U:=by simp [U]
  have bu:b∉U:=by simp [U]
  have ub:∀ i∈U,(c i:ℝ)≤(c b:ℝ):=by
    intro i hi
    exact bounds i (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
  let M:=actualRecurrences F hF c x b bx U xu bu ub
  have H:=heterogeneous_full_bound M hF (NNReal.coe_nonneg _) ub U (Subset.rfl)
  have E:insert b (insert x U)=(Finset.univ:Finset (Fin n)):=by
    ext i
    simp [U]
    tauto
  change 24*revTest (oneRandomStages F c x) id (insert b (insert x U))≤
    25*hidSet (oneRandomStages F c x) (insert b (insert x U)) at H
  rw [E] at H
  simpa [revTest,hidSet,revealedOrder,hiddenOrder] using H

theorem heterogeneous_one_random_bound_no_high {n:ℕ}(hn:2≤n)(F:ℝ→ℝ)(hF:StageShape F)
    (c:Fin n→NNReal)(x:Fin n):
    24*revealedOrder (oneRandomStages F c x)≤25*hiddenOrder (oneRandomStages F c x):=by
  have hne:((Finset.univ:Finset (Fin n)).erase x).Nonempty:=by
    apply card_pos.mp
    rw [card_erase_of_mem (mem_univ x),card_univ,Fintype.card_fin]
    omega
  obtain ⟨b,hb,hm⟩:=Finset.exists_max_image (Finset.univ.erase x) c hne
  apply heterogeneous_one_random_bound F hF c x b (mem_erase.mp hb).1
  intro i hi
  exact_mod_cast hm i (mem_erase.mpr ⟨hi,mem_univ i⟩)

/-- The actual arbitrary-integrable-law theorem for uniformly random
independent labeled offers, all but one deterministic and nonnegative. -/
theorem heterogeneous_one_random_integrable {Ω:Type*}[MeasurableSpace Ω]
    (P:Measure Ω)[IsProbabilityMeasure P](X:Ω→ℝ)(hx:Measurable X)
    (ix:Integrable X P)(px:∀ᵐ w ∂P,0≤X w)
    {n:ℕ}(hn:2≤n)(c:Fin n→NNReal)(x:Fin n):
    24*revealedOrder (oneRandomStages (integralStage P X) c x)≤
      25*hiddenOrder (oneRandomStages (integralStage P X) c x):=
  heterogeneous_one_random_bound_no_high hn _ (integrable_stage_shape P X hx ix px) c x

#print axioms finite_stage_shape
#print axioms integrable_stage_shape
#print axioms heterogeneous_one_random_bound_no_high
#print axioms heterogeneous_one_random_integrable
end
end HeterogeneousSure
end OrderValue
