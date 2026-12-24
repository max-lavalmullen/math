import MathProofs.OrderValueStrongAverage.Affine49Actual
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section
set_option maxHeartbeats 0

/-- An actual rare-spike law approaching the exact compactified 49-active
extremizer. All lower sure values remain active at every chosen probability. -/
theorem affine49_actual_near (ε:ℝ)(he:0<ε):
    ∃ (X:Law 2),
      let G:=oneRandomStages (stop X) Affine49.c42 (0:Fin 51)
      0<revealedOrder G ∧
      (activeSet (stop X) (Affine49.B:ℝ) Affine49.c42 Affine49.U42).card=49 ∧
      hiddenOrder G/revealedOrder G < (3541499584811/3564651350015:ℝ)+ε:=by
  let p:=min (1/100:ℝ) (ε/16)
  have pp:0<p:=lt_min (by norm_num) (by linarith)
  have p1:p≤1/100:=min_le_left _ _
  have pe:p≤ε/16:=min_le_right _ _
  let X:=spike p pp (by linarith)
  let c:=Affine49.c42
  let U:=Affine49.U42
  let F:=Affine49.F42
  let B:ℝ:=Affine49.B
  let Gp:=oneRandomStages (stop X) c (0:Fin 51)
  let Ga:=oneRandomStages F c (0:Fin 51)
  have xu:(0:Fin 51)∉U:=by simp [U,Affine49.U42]
  have bu:(1:Fin 51)∉U:=by simp [U,Affine49.U42]
  have cb:(c 1:ℝ)=B:=by norm_num [c,B,Affine49.c42,Affine49.Bnn]
  have hc:∀ k∈U,c k=if Affine49.high k then Affine49.Ann else Affine49.Dnn:=by
    intro k hk
    have H:k≠1:=(mem_erase.mp hk).1
    simp [c,Affine49.c42,H]
  have B2:B≤2:=by norm_num [B,Affine49.B]
  have B0:0≤B:=by norm_num [B,Affine49.B]
  have bounds:∀ i∈U,(c i:ℝ)≤(c 1:ℝ):=by
    intro i hi
    rw [hc i hi,cb]
    split <;> norm_num [B,Affine49.Ann,Affine49.Dnn,Affine49.a,Affine49.d,Affine49.B]
  have pinv:2≤1/p:=by
    apply (le_div_iff₀ pp).mpr
    linarith
  have stop_p(t:ℝ)(t0:0≤t)(t2:t≤2):stop X t=1+(1-p)*t:=by
    unfold X
    exact spike_stop p pp (by linarith) t t0 (t2.trans pinv)
  have boundTop(S:Finset (Fin 51))(hs:S⊆U):0≤top c S ∧ top c S≤2:=by
    refine ⟨top_nonneg _ _,?_⟩
    apply top_le c (by norm_num)
    intro i hi
    exact (bounds i (hs hi)).trans (cb.symm ▸ B2)
  have upper(t:ℝ)(t0:0≤t)(t2:t≤2):stop X t≤F t+2*p:=by
    rw [stop_p t t0 t2]
    dsimp [F,Affine49.F42]
    nlinarith only [mul_nonneg pp.le t0,pp.le]
  have lower(t:ℝ)(t0:0≤t)(t2:t≤2):F t≤stop X t+2*p:=by
    rw [stop_p t t0 t2]
    dsimp [F,Affine49.F42]
    nlinarith only [mul_nonneg pp.le (sub_nonneg.mpr t2)]
  let M:=actualRecurrences (stop X) (finite_stage_shape X) c 0 1 (by decide) U xu bu bounds
  let Q:=actualRecurrences F Affine49.affineShape c 0 1 (by decide) U xu bu bounds
  have u1:=recurrences_le_shift M Q (2*p) (by positivity)
    (upper _ (NNReal.coe_nonneg _) (cb.symm ▸ B2))
    (fun S hs=>upper _ (boundTop S hs).1 (boundTop S hs).2) U Subset.rfl
  have u2:=recurrences_le_shift Q M (2*p) (by positivity)
    (lower _ (NNReal.coe_nonneg _) (cb.symm ▸ B2))
    (fun S hs=>lower _ (boundTop S hs).1 (boundTop S hs).2) U Subset.rfl
  have full:insert (1:Fin 51) (insert 0 U)=univ:=by
    ext i;simp [U,Affine49.U42];tauto
  have HB:M.HB U≤Q.HB U+2*p:=u1.2.2.1
  have RB:Q.RB U≤M.RB U+2*p:=u2.2.2.2
  change hidSet Gp (insert 1 (insert 0 U))≤hidSet Ga (insert 1 (insert 0 U))+2*p at HB
  change revTest Ga id (insert 1 (insert 0 U))≤revTest Gp id (insert 1 (insert 0 U))+2*p at RB
  rw [full] at HB RB
  change hiddenOrder Gp≤hiddenOrder Ga+2*p at HB
  change revealedOrder Ga≤revealedOrder Gp+2*p at RB
  have A:=Affine49.actual_group42
  change hiddenOrder Ga=(Affine49.hb 13 36:ℝ) ∧ revealedOrder Ga=(Affine49.rb 13 36:ℝ) ∧ _ at A
  rw [A.1] at HB
  rw [A.2.1] at RB
  have H0:(Affine49.hb 13 36:ℝ)=(3541499584811/1452012712500:ℝ):=by rw [Affine49.h_final49];norm_num
  have R0:(Affine49.rb 13 36:ℝ)=(313009/127500:ℝ):=by rw [Affine49.r_final49];norm_num
  rw [H0] at HB
  rw [R0] at RB
  have Rp:1<revealedOrder Gp:=by linarith only [RB,p1]
  have active:activeSet (stop X) B c U=U:=by
    ext i
    rw [active_mem]
    constructor
    · exact And.left
    · intro hi
      refine ⟨hi,?_⟩
      rw [hc i hi]
      split
      · change B≤stop X (Affine49.a:ℝ)
        rw [stop_p] <;> norm_num [B,Affine49.B,Affine49.a] <;> linarith only [p1]
      · change B≤stop X (Affine49.d:ℝ)
        rw [stop_p] <;> norm_num [B,Affine49.B,Affine49.d] <;> linarith only [p1]
  refine ⟨X,by linarith,?_,?_⟩
  · change (activeSet (stop X) B c U).card=49
    rw [active]
    decide
  · change hiddenOrder Gp/revealedOrder Gp < _+ε
    apply (div_lt_iff₀ (by linarith : 0<revealedOrder Gp)).mpr
    have K:=mul_le_mul_of_nonneg_left RB (by norm_num : 0≤(3541499584811/3564651350015:ℝ))
    have L:=mul_lt_mul_of_pos_left Rp he
    nlinarith only [HB,K,L,pe,pp]

#print axioms affine49_actual_near
end
end StrongAverage
end HeterogeneousSure
end OrderValue
