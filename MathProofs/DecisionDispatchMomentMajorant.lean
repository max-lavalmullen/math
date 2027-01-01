import MathProofs.DecisionDispatchMomentDual
namespace DecisionDispatch
open Finset Set
noncomputable section
variable {I C:Type} [Fintype I] [Fintype C] [DecidableEq C]
theorem moment_functional_coordinates (L:((C→ℝ)×ℝ)→L[ℝ]ℝ) (x:C→ℝ):
    L (x,0)=∑ c,x c*L (Pi.single c 1,0) := by
  have E:((x,0):(C→ℝ)×ℝ)=∑ c,x c•((Pi.single c 1,0):(C→ℝ)×ℝ):=by
    ext c
    · change x c = (RingHom.fst (C→ℝ) ℝ (∑ c',x c'•((Pi.single c' 1,0):(C→ℝ)×ℝ))) c
      rw [map_sum]
      simp [Finset.sum_apply,Pi.single_apply,Pi.smul_apply,smul_eq_mul,mul_ite]
    · change 0 = RingHom.snd (C→ℝ) ℝ (∑ c',x c'•((Pi.single c' 1,0):(C→ℝ)×ℝ))
      rw [map_sum]
      simp
  conv_lhs => rw [E]
  simp only [map_sum,map_smul,smul_eq_mul]
theorem finite_moment_linear_majorant (a:I→C→ℝ) (b:C→ℝ) (f:I→ℝ) (B ε:ℝ)
    (he:0<ε) (ne:(finiteMomentSet a b).Nonempty)
    (upper:∀ p∈finiteMomentSet a b,∑ i,p i*f i≤B):
    ∃ lam:C→ℝ,∀ i,f i<B+ε+∑ c,lam c*(b c-a i c) := by
  obtain ⟨L,pos,H⟩:=finite_moment_approx_dual a b f B ε he ne upper
  refine ⟨fun c=>L (Pi.single c 1,0)/L (0,1),?_⟩
  intro i
  have E:=moment_functional_coordinates L (b-a i)
  have Z:L (b-a i,0)/L (0,1)=∑ c,L (Pi.single c 1,0)/L (0,1)*(b c-a i c):=by
    rw [E,sum_div]
    apply sum_congr rfl;intro c _
    simp only [Pi.sub_apply];ring
  exact Z ▸ H i
/-- Any affine majorant gives a bound on the actual finite-moment feasible class. -/
theorem finite_moment_majorant_weak (a:I→C→ℝ) (b:C→ℝ) (f:I→ℝ)
    (B:ℝ) (lam:C→ℝ) (major:∀ i,f i≤B+∑ c,lam c*(b c-a i c))
    (p:I→ℝ) (hp:p∈finiteMomentSet a b):
    (∑ i,p i*f i)≤B := by
  obtain ⟨pn,ps,pm⟩:=hp
  calc
    _≤∑ i,p i*(B+∑ c,lam c*(b c-a i c)):=sum_le_sum fun i _=>mul_le_mul_of_nonneg_left (major i) (pn i)
    _=B:=by
      simp_rw [mul_add,mul_sum,sum_add_distrib]
      rw [←sum_mul,ps,one_mul]
      rw [sum_comm]
      suffices H : (∑ c,∑ i,p i*(lam c*(b c-a i c)))=0 by rw [H,add_zero]
      apply sum_eq_zero;intro c _
      calc
        _ = lam c*(b c*(∑ i,p i)-(∑ i,p i*a i c)):=by
          rw [mul_sub,mul_comm (b c),sum_mul,mul_sum,mul_sum,←sum_sub_distrib]
          apply sum_congr rfl;intro i _;ring
        _=0:=by rw [ps,mul_one,pm c,sub_self,mul_zero]
#print axioms moment_functional_coordinates
#print axioms finite_moment_linear_majorant
#print axioms finite_moment_majorant_weak
end
end DecisionDispatch
