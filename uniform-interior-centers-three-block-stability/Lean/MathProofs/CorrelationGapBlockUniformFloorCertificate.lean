import MathProofs.CorrelationGapBlockAffineTrajectoryRealization
import MathProofs.CorrelationGapBlockFiniteMomentRankCert
namespace MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.DiameterGrid.UniformFloorCertificate
open Finset MathProofs.FiniteMomentCompression MathProofs.DiametralMixtures
noncomputable section
set_option maxHeartbeats 0

structure Cert where
  S : Finset (Fin 20)
  U : Finset (Fin 20)
  y : Fin 5→ℚ
  lo : ℚ
  hi : ℚ
  m : ℚ
  b : ℚ
  A : Fin 20→ℚ
  B : Fin 20→ℚ
  L : Fin 20→Fin 5→ℚ

def dualQ(c:Cert)(i:Fin 20):ℚ:=∑j,c.y j*feature i j
def dualOK(c:Cert):Prop:=
  (∀i∈c.S,0≤dualQ c i) ∧ (∀i∈c.S,i∉c.U→0<dualQ c i) ∧
  (∑i∈c.S,dualQ c i=1) ∧
  (∑j,c.y j*slopeTarget j=c.m) ∧ (∑j,c.y j*interceptTarget j=c.b)
instance (c:Cert):Decidable (dualOK c):=by unfold dualOK;infer_instance
def witnessOK(c:Cert):Prop:=
  (∀i,0≤c.A i*c.lo+c.B i)∧(∀i,0≤c.A i*c.hi+c.B i)∧
  (∀i∈c.S,c.m*c.lo+c.b≤c.A i*c.lo+c.B i)∧
  (∀i∈c.S,c.m*c.hi+c.b≤c.A i*c.hi+c.B i)∧
  (∀i,i∉c.S→c.A i=0∧c.B i=0)∧
  (∀j,∑i,c.A i*feature i j=slopeTarget j)∧
  (∀j,∑i,c.B i*feature i j=interceptTarget j)
instance (c:Cert):Decidable (witnessOK c):=by unfold witnessOK;infer_instance
def rankOK(c:Cert):Prop:=∀i∈c.U,∀j∈c.U,(∑v,c.L i v*feature j v)=if i=j then 1 else 0
instance (c:Cert):Decidable (rankOK c):=by unfold rankOK;infer_instance

def dual(c:Cert)(i:Fin 20):ℝ:=dotMoment (fun j=>(c.y j:ℝ)) (feat i)
def radius(c:Cert)(g:ℝ):ℝ:=(c.m:ℝ)*g+(c.b:ℝ)
def center(c:Cert)(g:ℝ):Fin 20→ℝ:=lawAffine c.A c.B g

theorem dual_cast(c:Cert)(i:Fin 20):dual c i=(dualQ c i:ℝ):=by
  unfold dual dualQ dotMoment feat
  push_cast
  rfl
theorem target_affine(g:ℝ)(j:Fin 5):target g j=(slopeTarget j:ℝ)*g+(interceptTarget j:ℝ):=by
  fin_cases j <;> norm_num [target,slopeTarget,interceptTarget] <;> ring
theorem dual_value(c:Cert)(V:dualOK c)(g:ℝ):dotMoment (fun j=>(c.y j:ℝ)) (target g)=radius c g:=by
  have E:(∑j,(c.y j:ℝ)*(slopeTarget j:ℝ))=(c.m:ℝ):=by exact_mod_cast V.2.2.2.1
  have F:(∑j,(c.y j:ℝ)*(interceptTarget j:ℝ))=(c.b:ℝ):=by exact_mod_cast V.2.2.2.2
  unfold dotMoment radius
  simp_rw [target_affine,mul_add,sum_add_distrib,←mul_assoc,←sum_mul,E,F]
theorem dual_sum(c:Cert)(V:dualOK c):∑i∈c.S,dual c i=1:=by
  simp_rw [dual_cast]
  exact_mod_cast V.2.2.1
theorem dual_nn(c:Cert)(V:dualOK c)(i:Fin 20)(hi:i∈c.S):0≤dual c i:=by
  rw [dual_cast]
  exact_mod_cast V.1 i hi
theorem dual_pos(c:Cert)(V:dualOK c)(i:Fin 20)(hi:i∈c.S)(hu:i∉c.U):0<dual c i:=by
  rw [dual_cast]
  exact_mod_cast V.2.1 i hi hu
theorem dual_expect(c:Cert)(V:dualOK c)(g:ℝ)(p:Fin 20→ℝ)(off:∀i,i∉c.S→p i=0)
    (pm:∀j,∑i,p i*feat i j=target g j):∑i∈c.S,p i*dual c i=radius c g:=by
  calc
    _ = ∑i,p i*dual c i:=sum_subset (subset_univ c.S) (fun i _ H=>by rw [off i H,zero_mul])
    _ = dotMoment (fun j=>(c.y j:ℝ)) (target g):=expected_dot p feat _ _ pm
    _ = radius c g:=dual_value c V g

theorem upper(c:Cert)(V:dualOK c)(g r:ℝ)(p:Fin 20→ℝ)(off:∀i,i∉c.S→p i=0)
    (pm:∀j,∑i,p i*feat i j=target g j)(H:∀i∈c.S,r≤p i):r≤radius c g:=by
  have E:∑i∈c.S,r*dual c i≤∑i∈c.S,p i*dual c i:=
    sum_le_sum (fun i hi=>mul_le_mul_of_nonneg_right (H i hi) (dual_nn c V i hi))
  rwa [←mul_sum,dual_sum c V,mul_one,dual_expect c V g p off pm] at E

theorem tight(c:Cert)(V:dualOK c)(g:ℝ)(p:Fin 20→ℝ)(off:∀i,i∉c.S→p i=0)
    (pm:∀j,∑i,p i*feat i j=target g j)(H:∀i∈c.S,radius c g≤p i)
    (i:Fin 20)(hi:i∈c.S)(hu:i∉c.U):p i=radius c g:=by
  have E:∑x∈c.S,(p x-radius c g)*dual c x=0:=by
    simp_rw [sub_mul,sum_sub_distrib,←mul_sum]
    rw [dual_expect c V g p off pm,dual_sum c V,mul_one,sub_self]
  have N:∀x∈c.S,0≤(p x-radius c g)*dual c x:=fun x hx=>mul_nonneg (sub_nonneg.mpr (H x hx)) (dual_nn c V x hx)
  have C:=single_le_sum (fun x hx=>N x hx) hi
  rw [E] at C
  apply le_antisymm _ (H i hi)
  by_contra K
  exact (not_lt_of_ge C) (mul_pos (sub_pos.mpr (lt_of_not_ge K)) (dual_pos c V i hi hu))

theorem center_off(c:Cert)(W:witnessOK c)(g:ℝ)(i:Fin 20)(hi:i∉c.S):center c g i=0:=by
  obtain ⟨E,F⟩:=W.2.2.2.2.1 i hi
  simp [center,lawAffine,affineLaw,E,F]
theorem center_nn(c:Cert)(W:witnessOK c)(g:ℝ)(gl:(c.lo:ℝ)≤g)(gh:g≤(c.hi:ℝ)):∀i,0≤center c g i:=
  affine_nonnegative _ _ _ _ _ W.1 W.2.1 gl gh
theorem center_moments(c:Cert)(W:witnessOK c)(g:ℝ):∀j,∑i,center c g i*feat i j=target g j:=
  affine_moments _ _ g W.2.2.2.2.2.1 W.2.2.2.2.2.2
theorem center_floor(c:Cert)(W:witnessOK c)(g:ℝ)(gl:(c.lo:ℝ)≤g)(gh:g≤(c.hi:ℝ)):∀i∈c.S,radius c g≤center c g i:=by
  intro i hi
  have E:(c.m:ℝ)*(c.lo:ℝ)+(c.b:ℝ)≤(c.A i:ℝ)*(c.lo:ℝ)+(c.B i:ℝ):=by exact_mod_cast W.2.2.1 i hi
  have F:(c.m:ℝ)*(c.hi:ℝ)+(c.b:ℝ)≤(c.A i:ℝ)*(c.hi:ℝ)+(c.B i:ℝ):=by exact_mod_cast W.2.2.2.1 i hi
  exact affine_line_bound _ _ _ _ _ _ _ E F gl gh
theorem independent(c:Cert)(R:rankOK c):LinearIndepOn ℝ feat (c.U:Set (Fin 20)):=by
  apply rank_left_inverse feat c.U (fun i j=>(c.L i j:ℝ))
  intro i hi j hj
  have E:=R i hi j hj
  unfold dotMoment feat
  change (∑v,(c.L i v:ℝ)*(feature j v:ℝ))=if i=j then 1 else 0
  by_cases K:i=j
  · rw [if_pos K] at E ⊢
    exact_mod_cast E
  · rw [if_neg K] at E ⊢
    exact_mod_cast E

theorem unique(c:Cert)(V:dualOK c)(W:witnessOK c)(R:rankOK c)(g:ℝ)(gl:(c.lo:ℝ)≤g)(gh:g≤(c.hi:ℝ))
    (p:Fin 20→ℝ)(off:∀i,i∉c.S→p i=0)(pm:∀j,∑i,p i*feat i j=target g j)
    (H:∀i∈c.S,radius c g≤p i):p=center c g:=by
  let f:Fin 20→ℝ:=fun i=>if i∈c.S then radius c g else 0
  let q:=center c g
  have C (p':Fin 20→ℝ)(po:∀i,i∉c.S→p' i=0)(P:∀j,∑i,p' i*feat i j=target g j)
      (F:∀i∈c.S,radius c g≤p' i):∀i,i∉c.U→p' i-f i=0:=by
    intro i hi
    by_cases M:i∈c.S
    · simp [f,M,tight c V g p' po P F i M hi]
    · simp [f,M,po i M]
  have E: (fun i=>p i-f i)=(fun i=>q i-f i):=by
    apply independent_moment_unique feat c.U _ _ (independent c R)
      (C p off pm H) (C q (center_off c W g) (center_moments c W g) (center_floor c W g gl gh))
    intro j
    simp_rw [sub_mul,sum_sub_distrib,pm j]
    change target g j-∑i,f i*feat i j=(∑i,center c g i*feat i j)-∑i,f i*feat i j
    rw [center_moments c W g j]
  funext i
  have K:=congrFun E i
  dsimp [q] at K
  linarith

#print axioms upper
#print axioms tight
#print axioms center_off
#print axioms center_nn
#print axioms center_moments
#print axioms center_floor
#print axioms unique
end
end MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.DiameterGrid.UniformFloorCertificate
