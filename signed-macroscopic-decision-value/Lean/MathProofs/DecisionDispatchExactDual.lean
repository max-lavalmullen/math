import MathProofs.DecisionDispatchMomentMajorant
import Mathlib.Analysis.Normed.Module.FiniteDimension
namespace DecisionDispatch
open Finset Set
noncomputable section
variable {I C:Type} [Fintype I] [Fintype C] [DecidableEq C]
/-- Finite-dimensional space of affine moment majorants, encoded by their values. -/
def majorantLinear (a:I→C→ℝ) (b:C→ℝ): (ℝ×(C→ℝ))→ₗ[ℝ](I→ℝ) where
  toFun z i:=z.1+∑ c,z.2 c*(b c-a i c)
  map_add' z w:=by ext i; simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,add_mul,sum_add_distrib];ring
  map_smul' t z:=by ext i;simp only [RingHom.id_apply,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,mul_add,mul_sum];ring
theorem majorant_mean (a:I→C→ℝ) (b:C→ℝ) (p:I→ℝ) (hp:p∈finiteMomentSet a b)
    (z:ℝ×(C→ℝ)):
    (∑ i,p i*majorantLinear a b z i)=z.1 := by
  obtain ⟨pn,ps,pm⟩:=hp
  change (∑ i,p i*(z.1+∑ c,z.2 c*(b c-a i c)))=z.1
  simp_rw [mul_add,mul_sum,sum_add_distrib]
  rw [←sum_mul,ps,one_mul,sum_comm]
  suffices h:(∑ c,∑ i,p i*(z.2 c*(b c-a i c)))=0 by rw [h,add_zero]
  apply sum_eq_zero;intro c _
  calc
    _=z.2 c*(b c*(∑ i,p i)-(∑ i,p i*a i c)):=by
      rw [mul_sub,mul_comm (b c),sum_mul,mul_sum,mul_sum,←sum_sub_distrib]
      apply sum_congr rfl;intro i _;ring
    _=0:=by rw [ps,mul_one,pm c,sub_self,mul_zero]
/-- If the moment class contains a strictly positive probability vector, exact
dual attainment follows via compactness of bounded majorant values, even when
the list of moment constraints is linearly redundant. -/
theorem finite_moment_exact_dual (a:I→C→ℝ) (b:C→ℝ) (f:I→ℝ) (B:ℝ)
    (p:I→ℝ) (hp:p∈finiteMomentSet a b) (pos:∀ i,0<p i)
    (upper:∀ q∈finiteMomentSet a b,∑ i,q i*f i≤B):
    ∃ lam:C→ℝ,∀ i,f i≤B+∑ c,lam c*(b c-a i c) := by
  let L:=majorantLinear a b
  let cost:(I→ℝ)→ℝ:=fun h=>∑ i,p i*h i
  let E:=cost f
  let K:Set (I→ℝ):= {h | h∈LinearMap.range L ∧ (∀ i,f i≤h i) ∧ cost h≤B+1}
  have ct:Continuous cost:=continuous_finset_sum _ fun i _=>continuous_const.mul (continuous_apply i)
  have closed:IsClosed K:=by
    have eq:K=(↑(LinearMap.range L):Set (I→ℝ))∩((⋂ i:I,{h:I→ℝ | f i≤h i})∩{h | cost h≤B+1}) := by
      ext h;simp [K]
    rw [eq]
    exact (LinearMap.range L).closed_of_finiteDimensional.inter ((isClosed_iInter fun i=>isClosed_le continuous_const (continuous_apply i)).inter (isClosed_le ct continuous_const))
  have box:IsCompact {h:I→ℝ | ∀ i:I,h i∈Icc (f i) (f i+(B+1-E)/p i)}:=
    isCompact_pi_infinite fun _=>isCompact_Icc
  have compact:IsCompact K:=box.of_isClosed_subset closed (by
    intro h hh i
    obtain ⟨hr,hf,hc⟩:=hh
    refine ⟨hf i,?_⟩
    have z:(∑ j,p j*(h j-f j))=cost h-E:=by
      simp_rw [mul_sub,sum_sub_distrib];rfl
    have U:p i*(h i-f i)≤∑ j,p j*(h j-f j):=
      single_le_sum (fun j _=>mul_nonneg (le_of_lt (pos j)) (sub_nonneg.mpr (hf j))) (mem_univ i)
    rw [z] at U
    have V:(h i-f i)≤(B+1-E)/p i:=(le_div_iff₀ (pos i)).mpr (by nlinarith)
    linarith)
  have approx (ε:ℝ) (he:0<ε) (hle:ε≤1):∃ h∈K,cost h=B+ε:=by
    obtain ⟨lam,H⟩:=finite_moment_linear_majorant a b f B ε he ⟨p,hp⟩ upper
    refine ⟨L (B+ε,lam),⟨⟨(B+ε,lam),rfl⟩,fun i=>le_of_lt (H i),?_⟩,?_⟩
    · change (∑ i,p i*majorantLinear a b (B+ε,lam) i)≤B+1
      rw [majorant_mean a b p hp];simp only [Prod.fst];linarith
    · exact majorant_mean a b p hp (B+ε,lam)
  obtain ⟨x,hx,hcost⟩:=approx 1 (by norm_num) (by norm_num)
  obtain ⟨h,hh,H⟩:=compact.exists_isMinOn ⟨x,hx⟩ ct.continuousOn
  have hle:cost h≤B:=by
    by_contra! e
    let ε:=min ((cost h-B)/2) 1
    have ep:0<ε:=lt_min (by linarith) (by norm_num)
    obtain ⟨y,hy,Y⟩:=approx ε ep (min_le_right _ _)
    have U:cost h≤cost y:=H hy
    rw [Y] at U
    have V:ε≤(cost h-B)/2:=min_le_left _ _
    linarith
  obtain ⟨⟨t,lam⟩,rfl⟩:=hh.1
  have T:cost (L (t,lam))=t:=majorant_mean a b p hp (t,lam)
  refine ⟨lam,fun i=>?_⟩
  have M:=hh.2.1 i
  change f i≤t+∑ c,lam c*(b c-a i c) at M
  linarith
#print axioms majorant_mean
#print axioms finite_moment_exact_dual
end
end DecisionDispatch
