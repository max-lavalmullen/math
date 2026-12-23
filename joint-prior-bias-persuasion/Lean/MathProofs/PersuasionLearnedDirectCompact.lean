import MathProofs.PersuasionLearnedDirectFeasibility
import MathProofs.PersuasionDirectPolytopeVertices

/-! The learned-cone direct set is compact, even with zero columns. The
empirical objective therefore has a genuine feasible maximizer rather
than a formal optimizer assumed to exist. -/
namespace JointPriorBiasPersuasion
open Set
open scoped BigOperators
noncomputable section

variable {I A : Type*} [Fintype I] [Fintype A]

def cappedLearnedCone (Q : Set (I → ℝ)) : Set (I → ℝ) :=
  (fun p : ℝ × (I → ℝ) ↦ p.1 • p.2) '' (Icc 0 (Fintype.card I:ℝ) ×ˢ Q)

theorem cappedLearnedCone_compact {Q : Set (I → ℝ)} (hQ : IsCompact Q) :
    IsCompact (cappedLearnedCone Q) :=
  (isCompact_Icc.prod hQ).image (continuous_fst.smul continuous_snd)

theorem direct_column_total_le_card (x : A → I → ℝ) (hx : DirectRows x) (a : A) :
    columnTotal (x a)≤(Fintype.card I:ℝ) := by
  unfold columnTotal
  calc
    _ ≤ ∑ i : I,(1:ℝ) := Finset.sum_le_sum fun i _ ↦
      (Finset.single_le_sum (fun b _ ↦ hx.1 b i) (Finset.mem_univ a)).trans_eq (hx.2 i)
    _ = _ := by simp

theorem column_normalize_scale {z : I → ℝ} (hp : 0<columnTotal z) :
    columnTotal z • normalizedColumn z=z := by
  funext i
  change columnTotal z*(z i/columnTotal z)=z i
  field_simp [hp.ne']

theorem normalize_capped_cone {Q : Set (I → ℝ)} (hQ : Q⊆likelihoodSimplex I)
    {p : I → ℝ} (hp : p∈cappedLearnedCone Q) :
    columnTotal p=0 ∨ normalizedColumn p∈Q := by
  obtain ⟨⟨t,q⟩,⟨ht,hq⟩,rfl⟩ := hp
  have ht' : columnTotal (t • q)=t := by
    classical
    unfold columnTotal
    simp only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,(hQ hq).2,mul_one]
  by_cases ht0 : t=0
  · exact Or.inl (ht'.trans ht0)
  · apply Or.inr
    have hEq : normalizedColumn (t • q)=q := by
      funext i
      change t*q i/columnTotal (t • q)=q i
      rw [ht']
      field_simp [ht0]
    rwa [hEq]

theorem learnedDirectSet_eq_capped (Q : A → Set (I → ℝ))
    (hQ : ∀ a, Q a⊆likelihoodSimplex I) (hne : ∀ a, (Q a).Nonempty) :
    learnedDirectSet Q = {x | DirectRows x ∧ ∀ a, x a∈cappedLearnedCone (Q a)} := by
  ext x
  constructor
  · intro hx
    refine ⟨hx.1,fun a ↦ ?_⟩
    rcases hx.2 a with hzero | hnorm
    · obtain ⟨q,hq⟩ := hne a
      refine ⟨(0,q),⟨⟨le_rfl,by positivity⟩,hq⟩,?_⟩
      exact (zero_smul ℝ q).trans (columnTotal_eq_zero_forces_zero (hx.1.1 a) hzero).symm
    · by_cases ht : columnTotal (x a)=0
      · obtain ⟨q,hq⟩ := hne a
        refine ⟨(0,q),⟨⟨le_rfl,by positivity⟩,hq⟩,?_⟩
        exact (zero_smul ℝ q).trans (columnTotal_eq_zero_forces_zero (hx.1.1 a) ht).symm
      · refine ⟨(columnTotal (x a),normalizedColumn (x a)),⟨⟨columnTotal_nonneg (hx.1.1 a),
          direct_column_total_le_card x hx.1 a⟩,hnorm⟩,?_⟩
        exact column_normalize_scale (lt_of_le_of_ne (columnTotal_nonneg (hx.1.1 a)) (Ne.symm ht))
  · rintro ⟨hrows,hcons⟩
    exact ⟨hrows,fun a ↦ normalize_capped_cone (hQ a) (hcons a)⟩

theorem directRows_compact : IsCompact {x : A → I → ℝ | DirectRows x} := by
  have h : {x : A → I → ℝ | DirectRows x} = weakDirectSet (fun _ ↦ 0) 0 (fun _ _ ↦ 0) := by
    ext x
    simp [weakDirectSet,weaklyWins,receiverLikelihoodScore]
  rw [h]
  exact weakDirectSet_compact _ _ _

theorem learnedDirectSet_compact (Q : A → Set (I → ℝ))
    (hQ : ∀ a, Q a⊆likelihoodSimplex I) (hne : ∀ a, (Q a).Nonempty) (hc : ∀ a, IsCompact (Q a)) :
    IsCompact (learnedDirectSet Q) := by
  have H : learnedDirectSet Q = {x : A → I → ℝ | DirectRows x} ∩
      ⋂ a, (fun x : A → I → ℝ ↦ x a) ⁻¹' cappedLearnedCone (Q a) := by
    rw [learnedDirectSet_eq_capped Q hQ hne]
    ext x
    simp
  rw [H]
  exact directRows_compact.inter_right (isClosed_iInter fun a ↦
    (cappedLearnedCone_compact (hc a)).isClosed.preimage (continuous_apply a))

theorem empirical_sender_has_learned_optimizer (Q : A → Set (I → ℝ))
    (hQ : ∀ a, Q a⊆likelihoodSimplex I) (hne : ∀ a, (Q a).Nonempty) (hc : ∀ a, IsCompact (Q a))
    (hP : (learnedDirectSet Q).Nonempty) (μhat : I → ℝ) (uS : A → I → ℝ) :
    ∃ x∈learnedDirectSet Q, ∀ z∈learnedDirectSet Q,
      directSenderObjective μhat uS z≤directSenderObjective μhat uS x :=
  (learnedDirectSet_compact Q hQ hne hc).exists_isMaxOn hP (directSenderObjective_continuous μhat uS).continuousOn

#print axioms learnedDirectSet_eq_capped
#print axioms learnedDirectSet_compact
#print axioms empirical_sender_has_learned_optimizer

end
end JointPriorBiasPersuasion
