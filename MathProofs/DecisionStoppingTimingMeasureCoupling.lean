import Mathlib
namespace DecisionStoppingTiming.MeasureCoupling
open MeasureTheory Set
open scoped ENNReal
noncomputable section
variable {X Y:Type*} [MeasurableSpace X] [MeasurableSpace Y]

def overlap (a b:Measure X):ℝ≥0∞:=(a⊓b) univ
def Joint (a:Measure X) (b:Measure Y) (j:Measure (X×Y)):Prop:=
  j.map Prod.fst=a ∧ j.map Prod.snd=b

theorem measure_map_mass {A B:Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ:Measure A) (f:A→B) (F:Measurable f):(μ.map f) univ=μ univ:=by
  rw [Measure.map_apply F MeasurableSet.univ,preimage_univ]

theorem joint_mass (a:Measure X) (b:Measure Y) (j:Measure (X×Y)) (J:Joint a b j):
    j univ=a univ:=by rw [←measure_map_mass j Prod.fst measurable_fst,J.1]

/-- A normalized product couples any finite measures of equal mass, including zero. -/
theorem product_coupling (a:Measure X) (b:Measure Y) [IsFiniteMeasure a] [IsFiniteMeasure b]
    (E:a univ=b univ):∃ j:Measure (X×Y),Joint a b j:=by
  by_cases H:a univ=0
  · have A:a=0:=Measure.measure_univ_eq_zero.mp H
    have B:b=0:=Measure.measure_univ_eq_zero.mp (E.symm.trans H)
    exact ⟨0,by simp [Joint,A,B]⟩
  · let j:Measure (X×Y):=(a univ)⁻¹ • a.prod b
    have L:(a univ)⁻¹*a univ=1:=ENNReal.inv_mul_cancel H (measure_ne_top a _)
    refine ⟨j,?_,?_⟩
    · unfold j;rw [Measure.map_smul,Measure.map_fst_prod,←E,smul_smul,L,one_smul]
    · unfold j;rw [Measure.map_smul,Measure.map_snd_prod,smul_smul,L,one_smul]

theorem submass (a:Measure X) [IsFiniteMeasure a] (m:ℝ≥0∞) (M:m≤a univ):
    ∃ b:Measure X,b≤a ∧ b univ=m:=by
  by_cases H:a univ=0
  · have Z:m=0:=le_antisymm (H ▸ M) bot_le
    exact ⟨0,bot_le,by simp [Z]⟩
  · let c:ℝ≥0∞:=m*(a univ)⁻¹
    have A:c≤1:=by
      unfold c
      calc
        _ ≤ a univ*(a univ)⁻¹:=mul_le_mul_right' M _
        _ = 1:=by rw [mul_comm,ENNReal.inv_mul_cancel H (measure_ne_top a _)]
    refine ⟨c • a,?_,?_⟩
    · apply Measure.le_iff.mpr
      intro s _
      rw [Measure.smul_apply,smul_eq_mul]
      exact (mul_le_mul_right' A _).trans_eq (one_mul _)
    · rw [Measure.smul_apply,smul_eq_mul]
      unfold c
      rw [mul_assoc,ENNReal.inv_mul_cancel H (measure_ne_top a _),mul_one]

theorem overlap_le_left (a b:Measure X):overlap a b≤a univ:= (show a⊓b≤a from inf_le_left) _
theorem overlap_le_right (a b:Measure X):overlap a b≤b univ:= (show a⊓b≤b from inf_le_right) _

theorem joint_overlap_le (a₀ a₁:Measure X) (b₀ b₁:Measure Y) (j₀ j₁:Measure (X×Y))
    (J₀:Joint a₀ b₀ j₀) (J₁:Joint a₁ b₁ j₁):
    overlap j₀ j₁ ≤ min (overlap a₀ a₁) (overlap b₀ b₁):=by
  have A:(j₀⊓j₁).map Prod.fst≤a₀⊓a₁:=le_inf
    (by rw [←J₀.1];exact Measure.map_mono inf_le_left measurable_fst)
    (by rw [←J₁.1];exact Measure.map_mono inf_le_right measurable_fst)
  have B:(j₀⊓j₁).map Prod.snd≤b₀⊓b₁:=le_inf
    (by rw [←J₀.2];exact Measure.map_mono inf_le_left measurable_snd)
    (by rw [←J₁.2];exact Measure.map_mono inf_le_right measurable_snd)
  unfold overlap
  apply le_min
  · rw [←measure_map_mass (j₀⊓j₁) Prod.fst measurable_fst];exact A _
  · rw [←measure_map_mass (j₀⊓j₁) Prod.snd measurable_snd];exact B _

theorem common_component (a₀ a₁:Measure X) (b₀ b₁:Measure Y)
    [IsFiniteMeasure a₀] [IsFiniteMeasure a₁] [IsFiniteMeasure b₀] [IsFiniteMeasure b₁]
    (E₀:a₀ univ=b₀ univ) (E₁:a₁ univ=b₁ univ) (O:overlap a₀ a₁≤overlap b₀ b₁):
    ∃ j₀ j₁:Measure (X×Y),Joint a₀ b₀ j₀ ∧ Joint a₁ b₁ j₁ ∧ overlap j₀ j₁=overlap a₀ a₁:=by
  let d:=a₀⊓a₁
  have d₀:d≤a₀:=inf_le_left
  have d₁:d≤a₁:=inf_le_right
  haveI df:IsFiniteMeasure d:=isFiniteMeasure_of_le a₀ d₀
  haveI bf:IsFiniteMeasure (b₀⊓b₁):=isFiniteMeasure_of_le b₀ inf_le_left
  obtain ⟨e,EB,EM⟩:=submass (b₀⊓b₁) (d univ) O
  have e₀:e≤b₀:=EB.trans inf_le_left
  have e₁:e≤b₁:=EB.trans inf_le_right
  haveI ef:IsFiniteMeasure e:=isFiniteMeasure_of_le b₀ e₀
  obtain ⟨k,K⟩:=product_coupling d e EM.symm
  have Z₀:(a₀-d) univ=(b₀-e) univ:=by rw [Measure.sub_apply MeasurableSet.univ d₀,Measure.sub_apply MeasurableSet.univ e₀,E₀,EM]
  have Z₁:(a₁-d) univ=(b₁-e) univ:=by rw [Measure.sub_apply MeasurableSet.univ d₁,Measure.sub_apply MeasurableSet.univ e₁,E₁,EM]
  obtain ⟨r₀,R₀⟩:=product_coupling (a₀-d) (b₀-e) Z₀
  obtain ⟨r₁,R₁⟩:=product_coupling (a₁-d) (b₁-e) Z₁
  let j₀:=r₀+k
  let j₁:=r₁+k
  have J₀:Joint a₀ b₀ j₀:=by
    constructor
    · unfold j₀;rw [Measure.map_add _ _ measurable_fst,R₀.1,K.1,Measure.sub_add_cancel_of_le d₀]
    · unfold j₀;rw [Measure.map_add _ _ measurable_snd,R₀.2,K.2,Measure.sub_add_cancel_of_le e₀]
  have J₁:Joint a₁ b₁ j₁:=by
    constructor
    · unfold j₁;rw [Measure.map_add _ _ measurable_fst,R₁.1,K.1,Measure.sub_add_cancel_of_le d₁]
    · unfold j₁;rw [Measure.map_add _ _ measurable_snd,R₁.2,K.2,Measure.sub_add_cancel_of_le e₁]
  refine ⟨j₀,j₁,J₀,J₁,le_antisymm ((joint_overlap_le _ _ _ _ _ _ J₀ J₁).trans (min_le_left _ _)) ?_⟩
  have H:k≤j₀⊓j₁:=le_inf (Measure.le_add_left le_rfl) (Measure.le_add_left le_rfl)
  change d univ≤(j₀⊓j₁) univ
  rw [←joint_mass _ _ _ K]
  exact H _

/-- General measurable least-favorable coupling (the other case is obtained
by switching the product coordinates). -/
theorem least_favorable_measurable (a₀ a₁:Measure X) (b₀ b₁:Measure Y)
    [IsFiniteMeasure a₀] [IsFiniteMeasure a₁] [IsFiniteMeasure b₀] [IsFiniteMeasure b₁]
    (E₀:a₀ univ=b₀ univ) (E₁:a₁ univ=b₁ univ):
    ∃ j₀ j₁:Measure (X×Y),Joint a₀ b₀ j₀ ∧ Joint a₁ b₁ j₁ ∧
      overlap j₀ j₁=min (overlap a₀ a₁) (overlap b₀ b₁):=by
  rcases le_total (overlap a₀ a₁) (overlap b₀ b₁) with H|H
  · obtain ⟨j₀,j₁,J₀,J₁,E⟩:=common_component a₀ a₁ b₀ b₁ E₀ E₁ H
    exact ⟨j₀,j₁,J₀,J₁,E.trans (min_eq_left H).symm⟩
  · obtain ⟨k₀,k₁,K₀,K₁,E⟩:=common_component b₀ b₁ a₀ a₁ E₀.symm E₁.symm H
    let j₀:=k₀.map Prod.swap
    let j₁:=k₁.map Prod.swap
    have J₀:Joint a₀ b₀ j₀:=by
      constructor
      · unfold j₀;rw [Measure.map_map measurable_fst measurable_swap];exact K₀.2
      · unfold j₀;rw [Measure.map_map measurable_snd measurable_swap];exact K₀.1
    have J₁:Joint a₁ b₁ j₁:=by
      constructor
      · unfold j₁;rw [Measure.map_map measurable_fst measurable_swap];exact K₁.2
      · unfold j₁;rw [Measure.map_map measurable_snd measurable_swap];exact K₁.1
    refine ⟨j₀,j₁,J₀,J₁,le_antisymm (joint_overlap_le _ _ _ _ _ _ J₀ J₁) ?_⟩
    have L:(k₀⊓k₁).map Prod.swap≤j₀⊓j₁:=le_inf (Measure.map_mono inf_le_left measurable_swap)
      (Measure.map_mono inf_le_right measurable_swap)
    rw [min_eq_right H,←E]
    unfold overlap
    rw [←measure_map_mass (k₀⊓k₁) Prod.swap measurable_swap]
    exact L _

#print axioms product_coupling
#print axioms common_component
#print axioms least_favorable_measurable
end
end DecisionStoppingTiming.MeasureCoupling
