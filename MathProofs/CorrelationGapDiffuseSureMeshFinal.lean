import MathProofs.CorrelationGapDiffuseSureMeshRatio
import MathProofs.CorrelationGapTwoSureAffineActualFinite
namespace MathProofs.DiffuseTwoSure
open Finset MathProofs.TwoSureAffineEnvelope MathProofs.TwoSureAffineSpike
noncomputable section
set_option maxHeartbeats 0
variable {ι:Type*} [DecidableEq ι]

def surePair (u v:ℝ):Bool→ℝ
  | false=>u
  | true=>v
def finiteRetention (S:Finset ι)(a:ι→ℝ)(u v:ℝ):ℝ:=
    hiddenValue (taggedRef a (surePair u v)) (twoSet S)/
      knownValue (taggedRef a (surePair u v)) (twoSet S) id

theorem finiteRetention_eq (S:Finset ι)(a:ι→ℝ)(u v:ℝ):
    finiteRetention S a u v=subsetHidden S a u v/subsetRevealed S a u v:=by
  unfold finiteRetention
  rw [two_hidden_value a _ _ (hiddenValue_empty _) (hiddenValue_rec _),
    two_known_tag_value a _ _ (knownValue_rec _).1 (knownValue_rec _).2]
  rfl

theorem actual_normalized_mesh (S:Finset ι)(a:ι→ℝ)(e u v:ℝ)(e0:0  ≤  e)
    (A:∀i∈S,0  ≤  a i ∧ a i  ≤  e)(N:total a S=1):
    |finiteRetention S a u v-diffuseH u v/diffuseR u v|  ≤  2*Real.sqrt e:=by
  rw [finiteRetention_eq]
  exact actual_ratio_mesh S a e u v e0 A N

theorem actual_scaled_mesh (S:Finset ι)(a:ι→ℝ)(e u v:ℝ)(e0:0  ≤  e)
    (A:∀i∈S,0  ≤  a i ∧ a i  ≤  e)(N:0 < total a S):
    |finiteRetention S a u v-diffuseH (u/total a S) (v/total a S)/
      diffuseR (u/total a S) (v/total a S)|  ≤  2*Real.sqrt (e/total a S):=by
  let c:ℝ:=(total a S)⁻¹
  have C:0<c:=inv_pos.mpr N
  have AN:total (fun i=>c*a i) S=1:=by
    rw [total_scale]
    exact inv_mul_cancel₀ (ne_of_gt N)
  have AA:∀i∈S,0  ≤  c*a i ∧ c*a i  ≤  c*e:=fun i hi=>
    ⟨mul_nonneg C.le (A i hi).1,mul_le_mul_of_nonneg_left (A i hi).2 C.le⟩
  have M:=actual_ratio_mesh S (fun i=>c*a i) (c*e) (c*u) (c*v) (mul_nonneg C.le e0) AA AN
  rw [subsetHidden_scale S a c u v C.le,subsetRevealed_scale S a c u v C.le,
    mul_div_mul_left _ _ (ne_of_gt C)] at M
  rw [finiteRetention_eq]
  simpa [c,div_eq_mul_inv,mul_comm] using M

theorem actual_diffuse_mesh_optimum :
    ∃l:ℝ,lambdaLower<l ∧ l<lambdaUpper ∧ objective l=0 ∧
      (∀u v:ℝ,0 ≤ u→u ≤ v→
        (diffuseR u v-diffuseH u v)/diffuseR u v ≤ l ∧
        ((diffuseR u v-diffuseH u v)/diffuseR u v=l ↔ u=1-Xcrit l ∧ v=u+Bcrit l)) ∧
      ∀(S:Finset ι)(a:ι→ℝ)(e:ℝ),0 ≤ e→(∀i∈S,0 ≤ a i ∧ a i ≤ e)→total a S=1→
        (∀u v:ℝ,0 ≤ u→u ≤ v→1-l-2*Real.sqrt e ≤ finiteRetention S a u v) ∧
        ∃u v:ℝ,0 ≤ u ∧ u ≤ v ∧ finiteRetention S a u v ≤ 1-l+2*Real.sqrt e:=by
  obtain ⟨l,lo,hi,R⟩:=root_exists
  refine ⟨l,lo,hi,R,(fun u v=>diffuse_global_sharp l u v lo hi R),?_⟩
  intro S a e e0 A N
  constructor
  · intro u v u0 uv
    rw [finiteRetention_eq]
    exact mesh_panel_lower l lo hi R S a e e0 A N u v u0 uv
  · obtain ⟨u,v,U,V,Q⟩:=mesh_panel_witness l lo hi R S a e e0 A N
    exact ⟨u,v,U,V,by rw [finiteRetention_eq];exact Q⟩

theorem objective_scalar (l:ℝ)(lo:lambdaLower≤l)(hi:l≤lambdaUpper):
    objective l=4*l*Xcrit l+(1-l)*(Bcrit l)^2-2*l*Bcrit l-10*l:=by
  obtain ⟨XE,BE,_,_,_,_,_,_,_,_⟩:=critical_properties l lo hi
  have X:=congrArg (fun y:ℝ=>y*Xcrit l) XE
  have B:=congrArg (fun y:ℝ=>y*Bcrit l) BE
  unfold objective Dnum Rnum
  nlinarith only [X,B]

theorem scalar_root_unique (l r:ℝ)(ll:lambdaLower<l)(lh:l<lambdaUpper)
    (rl:lambdaLower<r)(rh:r<lambdaUpper)
    (L:4*l*Xcrit l+(1-l)*(Bcrit l)^2-2*l*Bcrit l-10*l=0)
    (R:4*r*Xcrit r+(1-r)*(Bcrit r)^2-2*r*Bcrit r-10*r=0):l=r:=by
  exact root_unique l r ll lh ((objective_scalar l ll.le lh.le).trans L) rl rh
    ((objective_scalar r rl.le rh.le).trans R)

#print axioms objective_scalar
#print axioms scalar_root_unique
#print axioms finiteRetention_eq
#print axioms actual_normalized_mesh
#print axioms actual_scaled_mesh
#print axioms actual_diffuse_mesh_optimum
#print axioms diffuse_exact_max
#print axioms root_unique
#print axioms actual_hidden_mesh
#print axioms actual_revealed_mesh
#print axioms actual_ratio_mesh
#print axioms mesh_panel_lower
#print axioms mesh_panel_witness
end
end MathProofs.DiffuseTwoSure
