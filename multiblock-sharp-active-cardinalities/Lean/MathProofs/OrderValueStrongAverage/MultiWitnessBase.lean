import MathProofs.OrderValueStrongAverage.StagePerturbation
import MathProofs.OrderValueHeterogeneousSure.RepeatedActual
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section
set_option maxHeartbeats 0

def affineStage (t:ℝ):ℝ:=1+t
theorem affineStage_shape:StageShape affineStage where
  mono:=by intro x y h;dsimp [affineStage];linarith
  lower:=by intro t;dsimp [affineStage];linarith
  mean_nonneg:=by norm_num [affineStage]
  upper:=by intro t ht;norm_num [affineStage]
  put:=by intro a b ha hab;unfold affineStage;ring_nf;exact le_rfl

theorem affine_actual_near_base {n:ℕ}(c:Fin n→NNReal)(x b:Fin n)(bx:b≠x)(ρ:ℝ)
    (rho0:0≤ρ)(rho1:ρ≤1)(bcap:(c b:ℝ)≤199/100)
    (U:Finset (Fin n)) (hU:U=((univ:Finset (Fin n)).erase x).erase b)
    (hvals:∀ i∈U,1≤(c i:ℝ) ∧ (c i:ℝ)≤c b)
    (hr:2<revealedOrder (oneRandomStages affineStage c x))
    (hval:hiddenOrder (oneRandomStages affineStage c x)=ρ*revealedOrder (oneRandomStages affineStage c x))
    (ε:ℝ)(he:0<ε):
    ∃ (X:Law 2),
      let G:=oneRandomStages (stop X) c x
      0<revealedOrder G ∧ activeSet (stop X) (c b:ℝ) c U=U ∧
        hiddenOrder G/revealedOrder G<ρ+ε:=by
  subst U
  let U:=((univ:Finset (Fin n)).erase x).erase b
  let p:=min (1/100:ℝ) (ε/16)
  have pp:0<p:=lt_min (by norm_num) (by linarith)
  have p1:p≤1/100:=min_le_left _ _
  have pe:p≤ε/16:=min_le_right _ _
  let X:=spike p pp (by linarith)
  let F:=affineStage
  let B:ℝ:=c b
  let Gp:=oneRandomStages (stop X) c x
  let Ga:=oneRandomStages F c x
  have xu:x∉U:=by simp [U]
  have bu:b∉U:=by simp [U]
  have cb:(c b:ℝ)=B:=rfl
  have B2:B≤2:=bcap.trans (by norm_num)
  have B0:0≤B:=NNReal.coe_nonneg _
  have bounds:∀ i∈U,(c i:ℝ)≤(c b:ℝ):=by
    intro i hi
    exact (hvals i hi).2
  have pinv:2≤1/p:=by
    apply (le_div_iff₀ pp).mpr
    linarith
  have stop_p(t:ℝ)(t0:0≤t)(t2:t≤2):stop X t=1+(1-p)*t:=by
    unfold X
    exact spike_stop p pp (by linarith) t t0 (t2.trans pinv)
  have boundTop(S:Finset (Fin n))(hs:S⊆U):0≤top c S ∧ top c S≤2:=by
    refine ⟨top_nonneg _ _,?_⟩
    apply top_le c (by norm_num)
    intro i hi
    exact (bounds i (hs hi)).trans (cb.symm ▸ B2)
  have upper(t:ℝ)(t0:0≤t)(t2:t≤2):stop X t≤F t+2*p:=by
    rw [stop_p t t0 t2]
    dsimp [F,affineStage]
    nlinarith only [mul_nonneg pp.le t0,pp.le]
  have lower(t:ℝ)(t0:0≤t)(t2:t≤2):F t≤stop X t+2*p:=by
    rw [stop_p t t0 t2]
    dsimp [F,affineStage]
    nlinarith only [mul_nonneg pp.le (sub_nonneg.mpr t2)]
  let M:=actualRecurrences (stop X) (finite_stage_shape X) c x b bx U xu bu bounds
  let Q:=actualRecurrences F affineStage_shape c x b bx U xu bu bounds
  have u1:=recurrences_le_shift M Q (2*p) (by positivity)
    (upper _ (NNReal.coe_nonneg _) (cb.symm ▸ B2))
    (fun S hs=>upper _ (boundTop S hs).1 (boundTop S hs).2) U Subset.rfl
  have u2:=recurrences_le_shift Q M (2*p) (by positivity)
    (lower _ (NNReal.coe_nonneg _) (cb.symm ▸ B2))
    (fun S hs=>lower _ (boundTop S hs).1 (boundTop S hs).2) U Subset.rfl
  have full:insert b (insert x U)=univ:=by
    ext i;simp [U];tauto
  have HB:M.HB U≤Q.HB U+2*p:=u1.2.2.1
  have RB:Q.RB U≤M.RB U+2*p:=u2.2.2.2
  change hidSet Gp (insert b (insert x U))≤hidSet Ga (insert b (insert x U))+2*p at HB
  change revTest Ga id (insert b (insert x U))≤revTest Gp id (insert b (insert x U))+2*p at RB
  rw [full] at HB RB
  have HB' :hiddenOrder Gp≤hiddenOrder Ga+2*p:=by simpa [hiddenOrder,hidSet] using HB
  have RB' :revealedOrder Ga≤revealedOrder Gp+2*p:=by simpa [revealedOrder,revTest] using RB
  have H0:hiddenOrder Ga=ρ*revealedOrder Ga:=hval
  have R0:2<revealedOrder Ga:=hr
  rw [H0] at HB'
  have Rp:1<revealedOrder Gp:=by linarith only [RB',p1,R0]
  have active:activeSet (stop X) B c U=U:=by
    ext i
    rw [active_mem]
    constructor
    · exact And.left
    · intro hi
      refine ⟨hi,?_⟩
      have vv:=hvals i hi
      rw [stop_p _ (NNReal.coe_nonneg _) (vv.2.trans B2)]
      nlinarith only [p1,vv.1,mul_nonneg (by linarith only [p1] : 0≤1-p) (sub_nonneg.mpr vv.1),bcap]
  refine ⟨X,by linarith,?_,?_⟩
  · exact active
  · change hiddenOrder Gp/revealedOrder Gp < _+ε
    apply (div_lt_iff₀ (by linarith : 0<revealedOrder Gp)).mpr
    have K:=mul_le_mul_of_nonneg_left RB' rho0
    have L:=mul_lt_mul_of_pos_left Rp he
    nlinarith only [HB',K,L,pe,pp,mul_nonneg (sub_nonneg.mpr rho1) pp.le]

#print axioms affine_actual_near_base
end
end StrongAverage
end HeterogeneousSure
end OrderValue
