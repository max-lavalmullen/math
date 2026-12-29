import MathProofs.CorrelationGapBlockUniformFloorCertificate
namespace MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.DiameterGrid.UniformFloorCertificate
open Finset MathProofs.FiniteMomentCompression MathProofs.DiametralMixtures
noncomputable section
set_option maxHeartbeats 0

def pointOK(c:Cert)(g:ℚ)(q:Fin 20→ℚ):Prop:=
  (∀i,0≤q i)∧(∀i∈c.S,c.m*g+c.b≤q i)∧
  (∀i,i∉c.S→q i=0)∧
  (∀j,∑i,q i*feature i j=slopeTarget j*g+interceptTarget j)
instance (c:Cert)(g:ℚ)(q:Fin 20→ℚ):Decidable (pointOK c g q):=by unfold pointOK;infer_instance

theorem point_nn(c:Cert)(g:ℚ)(q:Fin 20→ℚ)(W:pointOK c g q):∀i,0≤(q i:ℝ):=by
  intro i
  exact_mod_cast W.1 i
theorem point_floor(c:Cert)(g:ℚ)(q:Fin 20→ℚ)(W:pointOK c g q):∀i∈c.S,radius c (g:ℝ)≤(q i:ℝ):=by
  intro i hi
  unfold radius
  exact_mod_cast W.2.1 i hi
theorem point_off(c:Cert)(g:ℚ)(q:Fin 20→ℚ)(W:pointOK c g q):∀i,i∉c.S→(q i:ℝ)=0:=by
  intro i hi
  exact_mod_cast W.2.2.1 i hi
theorem point_moments(c:Cert)(g:ℚ)(q:Fin 20→ℚ)(W:pointOK c g q):
    ∀j,∑i,(q i:ℝ)*feat i j=target (g:ℝ) j:=by
  intro j
  rw [target_affine]
  change (∑i,(q i:ℝ)*(feature i j:ℝ))=(slopeTarget j:ℝ)*(g:ℝ)+(interceptTarget j:ℝ)
  exact_mod_cast W.2.2.2 j

theorem point_unique(c:Cert)(g:ℚ)(q:Fin 20→ℚ)(V:dualOK c)(W:pointOK c g q)(R:rankOK c)
    (p:Fin 20→ℝ)(off:∀i,i∉c.S→p i=0)
    (pm:∀j,∑i,p i*feat i j=target (g:ℝ) j)
    (H:∀i∈c.S,radius c (g:ℝ)≤p i):p=(fun i=>(q i:ℝ)):=by
  let f:Fin 20→ℝ:=fun i=>if i∈c.S then radius c (g:ℝ) else 0
  have C (p':Fin 20→ℝ)(po:∀i,i∉c.S→p' i=0)
      (P:∀j,∑i,p' i*feat i j=target (g:ℝ) j)
      (F:∀i∈c.S,radius c (g:ℝ)≤p' i):∀i,i∉c.U→p' i-f i=0:=by
    intro i hi
    by_cases M:i∈c.S
    · simp [f,M,tight c V _ p' po P F i M hi]
    · simp [f,M,po i M]
  have E: (fun i=>p i-f i)=(fun i=>(q i:ℝ)-f i):=by
    apply independent_moment_unique feat c.U _ _ (independent c R)
      (C p off pm H) (C _ (point_off c g q W) (point_moments c g q W) (point_floor c g q W))
    intro j
    simp_rw [sub_mul,sum_sub_distrib,pm j,point_moments c g q W j]
  funext i
  have K:=congrFun E i
  linarith
#print axioms point_nn
#print axioms point_floor
#print axioms point_off
#print axioms point_moments
#print axioms point_unique
end
end MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.DiameterGrid.UniformFloorCertificate
