import MathProofs.OrderValueSharpGlobal.Core.SharpModel
import MathProofs.OrderValueSharpGlobal.Core.StabilityEnvelope
import MathProofs.OrderValueSharpGlobal.Core.StabilityCaps
namespace SharpIntervals
open OrderValue

def stabilityLeaf (C : CapsRegion) : Bool :=
  tightGuard (rInputs C) exactKBox && capStabilityCore C

set_option maxHeartbeats 9000000 in
theorem stabilityLeaf_law {C : CapsRegion} {r : Raw} {n m l : ℕ}
    {X : Law n} {Y : Law m} {Z : Law l}
    (T : Contains C r) (U : RawUnit r) (M : Represents r X Y Z)
    (ok : stabilityLeaf C = true) :
    12*(R3 X Y Z-H3 X Y Z)-exactK*(3*H3 X Y Z) +
      ((1:ℝ)/2^40)*(cap X 1+(cap X r.b-r.b*cap X 1)+(r.a-cap Y r.a)+(r.a-cap Z r.a)+(r.b-cap Z r.b-(r.b/r.a)*(r.a-cap Z r.a))) +
      ((1:ℝ)/2^22)*(r.a-(8-exactK)/(16-9*exactK))^2 ≤ 0 := by
  let a := r.a
  let b := r.b
  have ha0 : 0 ≤ a := model_a_nonneg U
  simp only [stabilityLeaf,Bool.and_eq_true] at ok
  obtain ⟨G,N⟩ := ok
  have GP := G
  simp only [tightGuard,Bool.and_eq_true,and_assoc] at GP
  have RG := GP.2.1
  have ins := rInputs_sound T.b T.ka T.kx T.ky T.kz T.kp T.ku T.kv ha0 U.kz.1 U.kz.2 RG
  dsimp only at ins
  change Inside (rInputs C).A a ∧ Inside (rInputs C).b b ∧ Inside (rInputs C).p r.p ∧
    Inside (rInputs C).E (b-r.u) ∧ Inside (rInputs C).V (b-r.v) ∧
    Inside (rInputs C).s ((r.p-r.x)/(1-b)) ∧
    Inside (rInputs C).S2 ((r.u-r.y)/(1-a)) ∧
    Inside (rInputs C).S3 ((r.v-r.z)/(b-a)) ∧
    Inside (rInputs C).t2 (a-(r.p+r.z)/2) ∧ Inside (rInputs C).t3 (a-(r.x+r.y)/2) ∧
    Inside (rInputs C).d2 (r.z-r.p) ∧ Inside (rInputs C).d3 (r.y-r.x) ∧
    Inside (rInputs C).dom (b-r.y) ∧ Inside (rInputs C).q (1-a) ∧
    Inside (rInputs C).loss (1-r.v) ∧ Inside (rInputs C).gap (b-a) ∧ Inside (rInputs C).cb (1-b) at ins
  obtain ⟨ha,hb,hp,e,v,s,s2,s3,t2,t3,d2,d3,B,q,L,ab,cb⟩ := ins
  have H := tightGuard_sound ha exactK_inside s cb ab d2 d3 t2 t3 G
  dsimp only at H
  obtain ⟨a0,ba,b1,pz,xy,t₂,t₃,e0,ee,w0,w1⟩ := H
  have dh : r.b-r.v-(r.b/r.a)*(r.a-r.z)=r.ba*r.kz-r.dv := by
    rw [raw_ba r]
    exact cap_D_identity a0.ne'
  have CC := sharp_cap_coordinates X Z a0 ba.le b1.le
  rw [M.hx,M.hp,M.hv,M.hz,dh] at CC
  have p0 : 0 ≤ r.p := by rw [←M.hp]; exact (cap_bounds X 1 zero_le_one).1
  have y0 : 0 ≤ a-r.y := by
    change 0 ≤ r.a-r.y
    rw [←M.hy]
    exact sub_nonneg.mpr (cap_bounds Y r.a a0.le).2.2
  have z0 : 0 ≤ a-r.z := by
    change 0 ≤ r.a-r.z
    rw [←M.hz]
    exact sub_nonneg.mpr (cap_bounds Z r.a a0.le).2.2
  have nn := capStabilityCore_sound T.b T.ka T.kx T.ky T.kz T.kp T.ku T.kv
  dsimp only at nn
  have pt3 : 0 < a+(a-r.y)-(r.b*r.p+(r.x-r.b*r.p)) := by linarith only [t₃]
  have Lf := nn a0 ba b1 pt3 p0 CC.1 y0 z0 CC.2 N
  change replayExpr a b exactK r.p (r.x-b*r.p) (a-r.y) (a-r.z) (r.ba*r.kz-r.dv) +
    ((1:ℝ)/2^40)*(r.p+(r.x-b*r.p)+(a-r.y)+(a-r.z)+(r.ba*r.kz-r.dv)) +
    ((1:ℝ)/2^22)*(a-(8-exactK)/(16-9*exactK))^2 ≤ 0 at Lf
  rw [← dh] at Lf
  apply sharp_stability_from_guarded_envelope X Y Z M.hX M.hY M.hZ a0 ba b1 exactK_nonneg
  · dsimp only
    rw [M.hp,M.hx,M.hy,M.hz]
    exact ⟨pz,xy,t₂,t₃,e0,ee,w0,w1⟩
  · rw [M.hp,M.hx,M.hy,M.hz,M.hv]
    exact Lf

#print axioms stabilityLeaf_law
end SharpIntervals
