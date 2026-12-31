import MathProofs.DecisionStoppingGeneralPayoffAffine
import MathProofs.DecisionStoppingCompatibilityStructure
namespace DecisionStoppingGeneralPayoff
noncomputable section
open MeasureTheory Finset Filter
open scoped MeasureTheory
variable {Ω A:Type*} {m₀:MeasurableSpace Ω} {μ:Measure Ω} [IsProbabilityMeasure μ] [Fintype A]

def affinePrefix (F:Filtration ℕ m₀) (s:Finset A) (offset:Ω→ℝ)
    (L:ℝ) (r:A→Ω→ℝ) (i:ℕ):ℝ :=
  (∫ x,offset x ∂μ)+L*(∫ x,menuProcess (μ:=μ) F s r i x ∂μ)

/-- Law-wise comparison of actual original payoff with a cost-dependent
lottery over dates. No common least-favourable law is assumed. -/
theorem affine_net_weighted_upper (F:Filtration ℕ m₀) (s:Finset A)
    (offset:Ω→ℝ) (OI:Integrable offset μ) (OB:∀ᵐ x ∂μ,|offset x|≤1)
    (L:ℝ) (HL:0<L) (r:A→Ω→ℝ)
    (RI:∀ a,Integrable (r a) μ) (RB:∀ a,∀ᵐ x ∂μ,|r a x|≤1)
    (W:ℕ→A→Ω→ℝ) (WI:∀ i a,Integrable (W i a) μ)
    (WA:∀ i a,StronglyMeasurable[F i] (W i a)) (WB:∀ i a,∀ᵐ x ∂μ,0≤W i a x ∧ W i a x≤1)
    (w:ℕ→Ω→ℝ) (EW:∀ i,∀ᵐ x ∂μ,w i x=∑ a∈s,W i a x)
    (wI:∀ i,Integrable (w i) μ) (wA:∀ i,StronglyMeasurable[F i] (w i))
    (wB:∀ i,∀ᵐ x ∂μ,0≤w i x ∧ w i x≤1)
    (wS:∀ i,∀ᵐ x ∂μ,∑ j∈range (i+1),w j x≤1)
    (c:ℕ→ℝ) (C0:c 0=0) (CN:∀ i,0≤c i) (CM:∀ i,c i≤c (i+1))
    (n:ℕ) (Total:∀ᵐ x ∂μ,∑ i∈range (n+1),w i x=1):
    menuNet (μ:=μ) s (affineReward offset L r) W w c n≤
      ∑ i∈range (n+1),compatibilityWeight c L n i*affinePrefix (μ:=μ) F s offset L r i:=by
  let d (i:ℕ):ℝ:=c i/L
  have E:(fun i=>L*d i)=c:=by funext i;dsimp [d];field_simp
  have U:=affine_menu_net offset OI OB L r RI RB s W WI WB w EW wI wB n Total d
  rw [E] at U
  rw [U]
  have H:=menu_net_weighted_upper F s r RI RB W WI WA WB w EW wI wA wB wS d
    (fun i=>div_nonneg (CN i) HL.le) (fun i=>div_le_div_of_nonneg_right (CM i) HL.le) n
  apply (add_le_add_left (mul_le_mul_of_nonneg_left H HL.le) _).trans_eq
  unfold affinePrefix compatibilityWeight
  have T:=dateWeight_sum d n (by simp [d,C0])
  simp_rw [mul_add,sum_add_distrib,←sum_mul]
  rw [show (∑ i∈range (n+1),dateWeight (fun j=>c j/L) n i)=1 from T,one_mul]
  congr 1
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  ring

/-- When the normalized menu attains a real action, its affine
transformation is a true conditional maximum, not a fictitious outside option. -/
theorem affine_prefix_attained (F:Filtration ℕ m₀) (s:Finset A)
    (offset:Ω→ℝ) (OI:Integrable offset μ) (L:ℝ) (HL:0<L) (r:A→Ω→ℝ)
    (RI:∀ a,Integrable (r a) μ) (i:ℕ)
    (H:∀ᵐ x ∂μ,∃ a∈s,menuProcess (μ:=μ) F s r i x=μ[r a|F i] x):
    ∀ᵐ x ∂μ,
      (∀ a∈s,μ[affineReward offset L r a|F i] x≤μ[offset|F i] x+L*menuProcess (μ:=μ) F s r i x) ∧
      (∃ a∈s,μ[affineReward offset L r a|F i] x=μ[offset|F i] x+L*menuProcess (μ:=μ) F s r i x):=by
  have E (a:A):μ[affineReward offset L r a|F i]=ᵐ[μ] fun x=>μ[offset|F i] x+L*μ[r a|F i] x:=by
    have T:=condExp_add OI ((RI a).const_mul L) (F i)
    have Q:=condExp_smul L (r a) (F i) (μ:=μ)
    have R:affineReward offset L r a=offset+L • r a:=by funext x;rfl
    rw [R]
    filter_upwards [T,Q] with x h q
    change μ[offset + L • r a|F i] x = (μ[offset|F i] + μ[L • r a|F i]) x at h
    rw [h,Pi.add_apply,q];rfl
  have T:∀ᵐ x ∂μ,∀ a,μ[affineReward offset L r a|F i] x=μ[offset|F i] x+L*μ[r a|F i] x:=ae_all_iff.mpr E
  filter_upwards [T,H] with x t h
  constructor
  · intro a ha
    rw [t a]
    exact add_le_add_left (mul_le_mul_of_nonneg_left (le_menu s (fun a=>μ[r a|F i] x) a ha) HL.le) _
  · obtain ⟨a,ha,ha'⟩:=h
    exact ⟨a,ha,by rw [t a,ha']⟩

#print axioms affine_net_weighted_upper
#print axioms affine_prefix_attained
end
end DecisionStoppingGeneralPayoff
