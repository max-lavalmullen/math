import MathProofs.CorrelationGapBlockEndpointFloorActualCore
namespace MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.DiameterGrid.UniformFloorCertificate.Endpoints.E0
open Finset MathProofs.FiniteMomentCompression MathProofs.DiametralMixtures
open MathProofs.CorrelationGapBlock MathProofs.CorrelationGapFinite
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def g:ℚ:=(0:ℚ)
theorem gap0: (cert 0).lo=g:=by decide +kernel
def exposeY:Fin 5 → ℚ:=![0,0,1,-2,3]
def targetQ:Fin 5 → ℚ:=![1,3,5,3,1/3]
theorem target_cast(j:Fin 5):((targetQ j:ℚ):ℝ)=target (g:ℝ) j:=by fin_cases j <;> norm_num [targetQ,target,g,Matrix.cons_val_four]
theorem zeroQ:(∑j,exposeY j*targetQ j)=0:=by decide +kernel
theorem nonnegQ:∀i:Fin 20,0 ≤ ∑j,exposeY j*feature i j:=by decide +kernel
theorem positiveQ:∀i:Fin 20,i ∉ (cert 0).S → 0<∑j,exposeY j*feature i j:=by decide +kernel
theorem support_iff(p:SortedGrid 3 → ℝ)(pn:∀x,0 ≤ p x)(pm:GridMoments p)(pp:(∑x,p x*gridProd x)=1/3+(g:ℝ)):
  sharp (g:ℝ) p ↔ posSupport (weights p)⊆(cert 0).S:=by
  constructor
  · intro _
    apply expose_support (weights p) feat (fun j=>(exposeY j:ℝ)) (target (g:ℝ)) univ (cert 0).S (fun i=>pn _)
      (subset_univ _) (DiameterGrid.moments p (g:ℝ) pm pp)
    · unfold dotMoment;simp_rw [←target_cast];exact_mod_cast zeroQ
    · intro i _;unfold dotMoment feat;change 0 ≤ (∑j,(exposeY j:ℝ)*(feature i j:ℝ));exact_mod_cast nonnegQ i
    · intro i _ hi;unfold dotMoment feat;change 0<(∑j,(exposeY j:ℝ)*(feature i j:ℝ));exact_mod_cast positiveQ i hi
  · intro _
    refine ⟨pn,pm,pp,?_⟩
    intro v _ _
    have E:DiameterProfile.H (g:ℝ)=0:=by simpa [g] using DiameterProfile.hE0
    rw [E]
    unfold tvDistance
    exact div_nonneg (sum_nonneg (fun _ _=>abs_nonneg _)) (by norm_num)
theorem sufficient0(p:SortedGrid 3 → ℝ)(pn:∀x,0 ≤ p x)(pm:GridMoments p)
    (pp:(∑x,p x*gridProd x)=1/3+((cert 0).lo:ℝ))(P:posSupport (weights p)⊆(cert 0).S):sharp ((cert 0).lo:ℝ) p:=by
  rw [gap0] at pp ⊢
  exact (support_iff p pn pm pp).mpr (P)
#print axioms support_iff
#print axioms sufficient0
end
end MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.DiameterGrid.UniformFloorCertificate.Endpoints.E0
