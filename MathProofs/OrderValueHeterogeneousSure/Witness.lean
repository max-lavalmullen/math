import MathProofs.OrderValueHeterogeneousSure.Zero
import MathProofs.OrderValueModel
namespace OrderValue
namespace HeterogeneousSure
open Finset
noncomputable section

def witnessSure {n:ℕ}(b a:Fin n)(i:Fin n):NNReal:=
  if i=b then 3/2 else if i=a then 1 else 0

/-- For every horizon of at least three offers, the classical rare-spike
three-offer witness is embedded by zero-payoff sure labels, exactly
preserving both values. -/
theorem heterogeneous_sharp_witness {n:ℕ}(hn:3≤n)(p:ℝ)(hp:0<p)(hP:p≤1/2):
    let x:Fin n:=⟨0,by omega⟩
    let b:Fin n:=⟨1,by omega⟩
    let a:Fin n:=⟨2,by omega⟩
    let X:=spike p hp (hP.trans (by norm_num))
    let G:=oneRandomStages (stop X) (witnessSure b a) x
    hiddenOrder G=2-3*p/4 ∧ revealedOrder G=(25-11*p)/12:=by
  dsimp only
  let x:Fin n:=⟨0,by omega⟩
  let b:Fin n:=⟨1,by omega⟩
  let a:Fin n:=⟨2,by omega⟩
  let X:=spike p hp (hP.trans (by norm_num))
  let F:=stop X
  let c:=witnessSure b a
  let B:ℝ:=(c b:ℝ)
  let U:=((Finset.univ:Finset (Fin n)).erase x).erase b
  have bx:b≠x:=by intro e;have J:=congrArg Fin.val e;dsimp [b,x] at J;omega
  have ax:a≠x:=by intro e;have J:=congrArg Fin.val e;dsimp [a,x] at J;omega
  have ab:a≠b:=by intro e;have J:=congrArg Fin.val e;dsimp [a,b] at J;omega
  have xu:x∉U:=by simp [U]
  have bu:b∉U:=by simp [U]
  have au:a∈U:=by simp [U,ax,ab]
  have Bval:B=3/2:=by simp [B,c,witnessSure]
  have ca:(c a:ℝ)=1:=by simp [c,witnessSure,ab]
  have rest (i:Fin n)(hi:i∈U)(ha:i≠a):c i=0:=by
    have ib:i≠b:=(mem_erase.mp hi).1
    simp [c,witnessSure,ib,ha]
  have bound:∀ i∈U,(c i:ℝ)≤B:=by
    intro i hi
    by_cases h:i=a
    · subst i;rw [ca,Bval];norm_num
    · rw [rest i hi h,NNReal.coe_zero,Bval];norm_num
  have shape:=finite_stage_shape X
  have F0:F 0=1:=by
    dsimp [F,X]
    rw [spike_stop _ _ _ _ le_rfl (by positivity)]
    ring
  have Pb:(3/2:ℝ)≤1/p:=(le_div_iff₀ hp).mpr (by linarith)
  have F1:F 1=2-p:=by
    dsimp [F,X]
    rw [spike_stop _ _ _ _ (by norm_num) (le_trans (by norm_num) Pb)]
    ring
  have FB:F B=5/2-3*p/2:=by
    rw [Bval]
    dsimp [F,X]
    rw [spike_stop _ _ _ _ (by norm_num) Pb]
    ring
  have muB:F 0≤B:=by rw [F0,Bval];norm_num
  have B0:0≤B:=NNReal.coe_nonneg _
  have acta:B≤F (c a):=by rw [ca,F1,Bval];linarith
  have activeE:activeSet F B c U={a}:=by
    ext i
    rw [active_mem,mem_singleton]
    constructor
    · rintro ⟨hi,H⟩
      by_contra hn
      rw [rest i hi hn,NNReal.coe_zero,F0,Bval] at H
      norm_num at H
    · rintro rfl
      exact ⟨au,acta⟩
  let M:=actualRecurrences F shape c x b bx U xu bu bound
  have H0:=hb_eq_pruned_zeros M shape B0 bound U (Subset.rfl) (fun i hi hn=>rest i hi (by change i∉activeSet F B c U at hn; rw [activeE,mem_singleton] at hn;exact hn))
  have R0:=rb_eq_prune M shape U (Subset.rfl)
  rw [activeE] at H0 R0
  have Hs:=h_singleton M a au
  have Rs:=r_singleton M muB a au acta
  rw [ca,F1,F0] at Hs
  rw [ca,F1] at Rs
  change 2*M.R {a}=2-p+B at Rs
  rw [Bval] at Rs
  norm_num at Hs Rs
  have hBs:=hb_rec_simple M shape bound {a} (singleton_subset_iff.mpr au)
  have rBs:=M.rb_rec {a} (singleton_subset_iff.mpr au)
  simp [hb_empty M muB,rb_empty M muB] at hBs rBs
  have hbase:base F B=2-3*p/4:=by unfold base;rw [FB,Bval];ring
  have Hle:M.H {a}≤B:=by rw [Bval];linarith only [Hs,hp]
  change (1+2:ℝ)*M.HB {a}=F B+max B (M.H {a})+base F B at hBs
  change (1+2:ℝ)*M.RB {a}=F B+M.R {a}+base F B at rBs
  rw [max_eq_left Hle,FB,hbase,Bval] at hBs
  rw [FB,hbase] at rBs
  have HH:M.HB U=2-3*p/4:=by linarith only [H0,hBs]
  have RR:M.RB U=(25-11*p)/12:=by linarith only [R0,rBs,Rs]
  have E:insert b (insert x U)=(Finset.univ:Finset (Fin n)):=by
    ext i; simp [U];tauto
  change hidSet (oneRandomStages F c x) (insert b (insert x U))=2-3*p/4 at HH
  change revTest (oneRandomStages F c x) id (insert b (insert x U))=(25-11*p)/12 at RR
  rw [E] at HH RR
  exact ⟨by simpa [hiddenOrder,hidSet] using HH,by simpa [revealedOrder,revTest] using RR⟩

theorem heterogeneous_sharpness {n:ℕ}(hn:3≤n)(η:ℝ)(ηp:0<η):
    ∃ (X:Law 2)(c:Fin n→NNReal)(x:Fin n),
      0<revealedOrder (oneRandomStages (stop X) c x) ∧
      hiddenOrder (oneRandomStages (stop X) c x) /
        revealedOrder (oneRandomStages (stop X) c x)<24/25+η:=by
  let p:=min (1/4:ℝ) (η/2)
  have hp:0<p:=lt_min (by norm_num) (by positivity)
  have hP:p≤1/2:=(min_le_left _ _).trans (by norm_num)
  let x:Fin n:=⟨0,by omega⟩
  let b:Fin n:=⟨1,by omega⟩
  let a:Fin n:=⟨2,by omega⟩
  let X:=spike p hp (hP.trans (by norm_num))
  let G:=oneRandomStages (stop X) (witnessSure b a) x
  have H:=heterogeneous_sharp_witness hn p hp hP
  change hiddenOrder G=2-3*p/4 ∧ revealedOrder G=(25-11*p)/12 at H
  refine ⟨X,witnessSure b a,x,?_,?_⟩
  · change 0<revealedOrder G
    rw [H.2];linarith only [hP]
  · change hiddenOrder G/revealedOrder G<24/25+η
    rw [H.1,H.2]
    have R:0<(25-11*p)/12:=by linarith only [hP]
    apply (div_lt_iff₀ R).mpr
    have q:p≤η/2:=min_le_right _ _
    have w:(39/300:ℝ)*p≤η* (25-11*p)/12:=by
      have E:(19:ℝ)≤25-11*p:=by linarith
      nlinarith only [q,ηp,mul_le_mul_of_nonneg_left E ηp.le]
    have r:2-3*p/4-(24/25:ℝ)*((25-11*p)/12)= (39/300:ℝ)*p:=by ring
    have Q:0<η* (25-11*p)/12-(39/300:ℝ)*p:=by
      have E:(19:ℝ)≤25-11*p:=by linarith
      nlinarith only [q,ηp,mul_le_mul_of_nonneg_left E ηp.le]
    nlinarith only [r,Q]
#print axioms heterogeneous_sharp_witness
#print axioms heterogeneous_sharpness
end
end HeterogeneousSure
end OrderValue
