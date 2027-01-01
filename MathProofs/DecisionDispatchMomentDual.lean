import MathProofs.DecisionDispatchMomentCompact
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.NormedSpace.HahnBanach.Separation
namespace DecisionDispatch
open Finset Set
noncomputable section
variable {I C:Type} [Fintype I] [Fintype C]
def momentLinear (a:I→C→ℝ) (f:I→ℝ):(I→ℝ)→ₗ[ℝ]((C→ℝ)×ℝ) where
  toFun p:= (fun c=>∑ i,p i*a i c,∑ i,p i*f i)
  map_add' p q:=by
    ext c <;> simp only [Prod.mk_add_mk,Pi.add_apply,add_mul,sum_add_distrib]
  map_smul' t p:=by
    ext c <;> simp only [RingHom.id_apply,Prod.smul_mk,Pi.smul_apply,smul_eq_mul,mul_assoc,←mul_sum]
theorem moment_linear_continuous (a:I→C→ℝ) (f:I→ℝ):
    Continuous (momentLinear a f) := by
  change Continuous (fun p:I→ℝ=>(fun c=>∑ i,p i*a i c,∑ i,p i*f i))
  apply Continuous.prodMk
  · apply continuous_pi;intro c
    exact continuous_finset_sum _ fun i _=>(continuous_apply i).mul continuous_const
  · exact continuous_finset_sum _ fun i _=>(continuous_apply i).mul continuous_const
/-- The finite moment upper envelope has supporting affine majorants with
arbitrarily small dual slack. This avoids assuming a dual optimizer exists
on the boundary of the moment domain. -/
theorem finite_moment_approx_dual (a:I→C→ℝ) (b:C→ℝ) (f:I→ℝ) (B ε:ℝ)
    (he:0<ε) (ne:(finiteMomentSet a b).Nonempty)
    (upper:∀ p∈finiteMomentSet a b,∑ i,p i*f i≤B):
    ∃ L:((C→ℝ)×ℝ)→L[ℝ]ℝ,0<L (0,1)∧
      ∀ i,f i<B+ε+L (b-a i,0)/L (0,1) := by
  classical
  let K:=momentLinear a f '' stdSimplex ℝ I
  have cv:Convex ℝ K:=(convex_stdSimplex ℝ I).linear_image (momentLinear a f)
  have comp:IsCompact K:=(isCompact_stdSimplex I).image (moment_linear_continuous a f)
  have outside:(b,B+ε)∉K:=by
    rintro ⟨p,hp,E⟩
    change (∀ i,0≤p i)∧(∑ i,p i=1) at hp
    change (fun c=>∑ i,p i*a i c,∑ i,p i*f i)=(b,B+ε) at E
    have m:∀ c,∑ i,p i*a i c=b c:=fun c=>congrFun (congrArg Prod.fst E) c
    have V:=congrArg Prod.snd E
    have H:=upper p ⟨hp.1,hp.2,m⟩
    dsimp at V;linarith
  obtain ⟨L,u,lo,hi⟩:=geometric_hahn_banach_closed_point cv comp.isClosed outside
  obtain ⟨p,hp⟩:=ne
  let v:=∑ i,p i*f i
  have hK:(b,v)∈K:=by
    refine ⟨p,⟨hp.1,hp.2.1⟩,?_⟩
    ext c
    · exact hp.2.2 c
    · rfl
  have V:v≤B:=upper p hp
  have E:L (b,v)<L (b,B+ε):=(lo _ hK).trans hi
  have D:L (b,B+ε)-L (b,v)=(B+ε-v)*L (0,1):=by
    rw [←L.map_sub]
    have H:((b,B+ε):(C→ℝ)×ℝ)-(b,v)=(B+ε-v)•((0,1):(C→ℝ)×ℝ):=by ext c <;> simp
    rw [H,L.map_smul,smul_eq_mul]
  have lp:0<L (0,1):=by
    have H:0<(B+ε-v)*L (0,1):=by rw [←D];linarith
    exact pos_of_mul_pos_right H (by linarith)
  refine ⟨L,lp,?_⟩
  intro i
  have ki:(a i,f i)∈K:=by
    let p:I→ℝ:=fun j=>if j=i then 1 else 0
    refine ⟨p,?_,?_⟩
    · change (∀ j,0≤p j)∧(∑ j,p j=1);constructor
      · intro j;unfold p;split <;> norm_num
      · simp [p]
    · change (fun c=>∑ j,p j*a j c,∑ j,p j*f j)=(a i,f i)
      ext c <;> simp [p,ite_mul]
  have H:L (a i,f i)<L (b,B+ε):=(lo _ ki).trans hi
  have F:L (b,B+ε)-L (a i,f i)=L (b-a i,0)+(B+ε-f i)*L (0,1):=by
    rw [←L.map_sub]
    have eq:((b,B+ε):(C→ℝ)×ℝ)-(a i,f i)=
      ((b-a i,0):(C→ℝ)×ℝ)+(B+ε-f i)•((0,1):(C→ℝ)×ℝ):=by ext c <;> simp
    rw [eq,L.map_add,L.map_smul,smul_eq_mul]
  have Q:0<L (b-a i,0)+(B+ε-f i)*L (0,1):=by rw [←F];linarith
  have A:f i-(B+ε)<L (b-a i,0)/L (0,1):=(lt_div_iff₀ lp).mpr (by nlinarith)
  linarith
#print axioms moment_linear_continuous
#print axioms finite_moment_approx_dual
end
end DecisionDispatch
