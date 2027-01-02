import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic
namespace DecisionDispatch
open Matrix Finset Filter Topology
noncomputable section
def momentMatrix {m:ℕ} (x:Fin m→ℝ):Matrix (Fin m) (Fin m) ℝ:=(vandermonde x)ᵀ
theorem momentMatrix_det_nonzero {m:ℕ} (x:Fin m→ℝ) (hx:Function.Injective x):
    (momentMatrix x).det≠0:=by unfold momentMatrix;rw [det_transpose];exact det_vandermonde_ne_zero_iff.mpr hx
theorem momentMatrix_apply {m:ℕ} (x:Fin m→ℝ) (i j:Fin m):
    momentMatrix x i j=(x j)^(i:ℕ):=rfl
/-- A positive finite atomic moment law with distinct nodes is stable under
simultaneously varying nodes and target moments. The eventual solution
has exact moments, not merely limits of approximate equations. -/
theorem positive_vandermonde_perturbation {m:ℕ}
    (x:ℕ→Fin m→ℝ) (x0:Fin m→ℝ) (q:ℕ→Fin m→ℝ) (q0 w0:Fin m→ℝ)
    (hx:∀ j,Tendsto (fun n=>x n j) atTop (𝓝 (x0 j))) (hxi:Function.Injective x0)
    (hq:∀ j,Tendsto (fun n=>q n j) atTop (𝓝 (q0 j)))
    (hw:∀ j,0<w0 j) (he:∀ i:Fin m,∑ j,w0 j*(x0 j)^(i:ℕ)=q0 i):
    ∃ w:ℕ→Fin m→ℝ,(∀ j,Tendsto (fun n=>w n j) atTop (𝓝 (w0 j))) ∧
      ∀ᶠ n:ℕ in atTop,(∀ j,0<w n j)∧(∀ i:Fin m,∑ j,w n j*(x n j)^(i:ℕ)=q n i):=by
  let A(n:ℕ):Matrix (Fin m) (Fin m) ℝ:=momentMatrix (x n)
  let A0:Matrix (Fin m) (Fin m) ℝ:=momentMatrix x0
  have T:Tendsto A atTop (𝓝 A0):=by
    apply tendsto_pi_nhds.mpr;intro i
    apply tendsto_pi_nhds.mpr;intro j
    exact (hx j).pow (i:ℕ)
  have nz:A0.det≠0:=momentMatrix_det_nonzero x0 hxi
  have Id:ContinuousAt Ring.inverse A0.det:=by rw [Ring.inverse_eq_inv'];exact continuousAt_inv₀ nz
  have invT:Tendsto (fun n=>(A n)⁻¹) atTop (𝓝 A0⁻¹):=(continuousAt_matrix_inv _ Id).tendsto.comp T
  let w(n:ℕ):Fin m→ℝ:=(A n)⁻¹ *ᵥ q n
  have L:A0 *ᵥ w0=q0:=by
    funext i
    unfold Matrix.mulVec dotProduct A0
    simp only [momentMatrix_apply,mul_comm]
    exact he i
  have E:A0⁻¹ *ᵥ q0=w0:=by rw [←L,mulVec_mulVec,nonsing_inv_mul A0 (isUnit_iff_ne_zero.mpr nz),one_mulVec]
  have W:Tendsto w atTop (𝓝 w0):=by
    rw [←E]
    apply tendsto_pi_nhds.mpr;intro i
    unfold w Matrix.mulVec dotProduct
    have H:=tendsto_finset_sum (univ:Finset (Fin m)) (fun j _=>
      ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp invT i) j).mul (hq j)))
    exact H
  have pos:∀ᶠ n:ℕ in atTop,∀ j,0<w n j:=
    Filter.eventually_all.mpr fun j=>(tendsto_const_nhds (x:=(0:ℝ))).eventually_lt (tendsto_pi_nhds.mp W j) (hw j)
  have detT:Tendsto (fun n=>(A n).det) atTop (𝓝 A0.det):=
    (continuous_id.matrix_det.continuousAt).tendsto.comp T
  have Ed:∀ᶠ n:ℕ in atTop,(A n).det≠0:=by
    rcases lt_or_gt_of_ne nz with h|h
    · exact (detT.eventually_lt (tendsto_const_nhds (x:=(0:ℝ))) h).mono fun _ z=>z.ne
    · exact ((tendsto_const_nhds (x:=(0:ℝ))).eventually_lt detT h).mono fun _ z=>z.ne'
  refine ⟨w,fun j=>tendsto_pi_nhds.mp W j,?_⟩
  filter_upwards [pos,Ed] with n pn dn
  refine ⟨pn,?_⟩
  have Q:A n *ᵥ w n=q n:=by unfold w;rw [mulVec_mulVec,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr dn),one_mulVec]
  intro i
  have E:=congrFun Q i
  unfold A Matrix.mulVec dotProduct at E
  simp only [momentMatrix_apply] at E
  calc
    _=∑ j,(x n j)^(i:ℕ)*w n j:=sum_congr rfl (fun j _=>mul_comm _ _)
    _=_:=E
#print axioms momentMatrix_det_nonzero
#print axioms momentMatrix_apply
#print axioms positive_vandermonde_perturbation
end
end DecisionDispatch
