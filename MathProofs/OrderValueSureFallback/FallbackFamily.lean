import MathProofs.OrderValueSureFallback.FallbackInf
import MathProofs.OrderValueExactTransfer
namespace Fallback
open OrderValue ManySure MeasureTheory Finset Filter Topology Set
noncomputable section

def lawFamily (k : ℕ) : Set (Fin k→ℝ→ℝ) :=
  {F | ∀ i, ∃ (P : Measure ℝ), IsProbabilityMeasure P ∧
    ∃ (X : ℝ→ℝ), Measurable X ∧ Integrable X P ∧ (∀ᵐ t ∂P,0≤X t) ∧
       integralStage P X 0=1 ∧ F i=integralStage P X}

theorem family_admissible (k : ℕ) : ∀ F∈lawFamily k,admissible F := by
  intro F h
  refine ⟨?_,?_,?_⟩
  · intro i u v huv
    obtain ⟨P,hP,X,hX,iX,nX,mX,E⟩:=h i
    letI:=hP
    rw [E]
    exact integrable_stage_OK P X hX iX nX u v huv
  · intro i
    obtain ⟨P,hP,X,hX,iX,nX,mX,E⟩:=h i
    letI:=hP
    rw [E]
    exact integrable_stage_cv P X hX iX nX
  · intro i t
    obtain ⟨P,hP,X,hX,iX,nX,mX,E⟩:=h i
    letI:=hP
    rw [E]
    exact integral_stage_unit_ge P X hX iX nX mX t

theorem finite_family {k : ℕ} (F : Fin k→ℝ→ℝ)
    (H : ∀ i, ∃ n : ℕ, ∃ X : Law n, mu X=1 ∧ stop X=F i) : F∈lawFamily k := by
  intro i
  obtain ⟨n,X,mX,E⟩:=H i
  refine ⟨atomicMeasure X,inferInstance,nonnegId,measurable_id.max measurable_const,
    integrable_atomic X _,Eventually.of_forall (fun t=>le_max_right t 0),?_,?_⟩
  · rw [atomic_nonnegId_stage,TwoSureSharp.stop_at_zero,mX]
  · rw [atomic_nonnegId_stage,E]

def unitLaw : Law 1 where
  p:=fun _=>1
  x:=fun _=>1
  pp:=fun _=>by norm_num
  xp:=fun _=>by norm_num
  mass:=by simp

theorem unitLaw_mean : mu unitLaw=1 := by simp [mu,unitLaw]
theorem unitLaw_stage : stop unitLaw=sure := by funext t;simp [stop,unitLaw,sure]

theorem lawFamily_nonempty (k : ℕ) : (lawFamily k).Nonempty :=
  ⟨fun _=>sure,finite_family _ (fun _=>⟨1,unitLaw,unitLaw_mean,unitLaw_stage⟩)⟩

theorem witness_family {k : ℕ} (a b c : Fin k) : witnessMaps a b c∈lawFamily k :=
  finite_family _ (fun i=>by obtain ⟨X,hX,E⟩:=witness_stage_law a b c i;exact ⟨2,X,hX,E⟩)

theorem baseWitness_exact {k : ℕ} (a b c : Fin k) (hab:a≠b) (hac:a≠c) (hbc:b≠c) :
    baseRetention (witnessMaps a b c)=246516634/249773107 := by
  let F:=witnessMaps a b c
  let p (i : Fin k) := i=a∨i=b∨i=c
  have E : (Finset.univ : Finset (Fin k)).filter p={a,b,c}:=by ext i;simp [p]
  have no:∀ i,¬p i→F i=sure:=by
    intro i hi
    have H : ¬(i=a∨i=b):=by intro h;exact hi (by rcases h with h|h;exact Or.inl h;exact Or.inr (Or.inl h))
    have J : i≠c:=by intro h;exact hi (Or.inr (Or.inr h))
    simp [F,witnessMaps,H,J]
  unfold baseRetention
  change baseHidden F Finset.univ/baseRevealed F Finset.univ=_
  rw [baseHidden_delete F (fun i t _=>witness_stage_ge a b c i t) p no _ _ rfl,
    baseRevealed_delete F (fun i t _=>witness_stage_ge a b c i t) p no _,E]
  unfold F
  rw [(witness_base_values a b c hab hac hbc).1,(witness_base_values a b c hab hac hbc).2]
  norm_num

def worstBase (k : ℕ) := baseInf (lawFamily k)
def worstSure (k m : ℕ) := expandedInf (lawFamily k) m

theorem worst_uniform (k m : ℕ) (hm:0<k+m) :
    |worstSure k m-worstBase k|≤(k:ℝ)/((k+m:ℕ):ℝ) :=
  uniform_inf (lawFamily k) (family_admissible k) (lawFamily_nonempty k) m hm

theorem worst_limit (k : ℕ) : Tendsto (worstSure k) atTop (𝓝 (worstBase k)) :=
  inf_limit (lawFamily k) (family_admissible k) (lawFamily_nonempty k)

theorem worst_small (k : ℕ) (hk:k≤2) : worstBase k=1 :=
  baseInf_small (lawFamily k) (family_admissible k) (lawFamily_nonempty k) hk

theorem worst_large (k : ℕ) (hk:3≤k) : worstBase k≤246516634/249773107 := by
  let a:Fin k:=⟨0,by omega⟩
  let b:Fin k:=⟨1,by omega⟩
  let c:Fin k:=⟨2,by omega⟩
  have hab:a≠b:=by intro h;have :=congrArg Fin.val h;norm_num [a,b] at this
  have hac:a≠c:=by intro h;have :=congrArg Fin.val h;norm_num [a,c] at this
  have hbc:b≠c:=by intro h;have :=congrArg Fin.val h;norm_num [b,c] at this
  unfold worstBase baseInf
  rw [←baseWitness_exact a b c hab hac hbc]
  exact csInf_le (base_bdd _ (family_admissible k)) ⟨witnessMaps a b c,witness_family a b c,rfl⟩

theorem vanishing_iff (k : ℕ) : worstBase k=1 ↔ k≤2 := by
  constructor
  · intro H
    by_contra! h
    have J:=worst_large k (by omega)
    rw [H] at J
    norm_num at J
  · exact worst_small k

#print axioms worst_uniform
#print axioms worst_limit
#print axioms vanishing_iff
#print axioms worst_large
end
end Fallback
