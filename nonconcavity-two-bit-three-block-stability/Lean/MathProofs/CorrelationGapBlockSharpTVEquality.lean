import MathProofs.CorrelationGapBlockSharpTV
namespace MathProofs.CorrelationGapBlockGridReduction
open Finset
noncomputable section
set_option maxHeartbeats 1500000
variable {T:Type*}[Fintype T][DecidableEq T]

theorem abs_sum_eq_iff_sign (f:T→ℝ):
    |∑i,f i|=∑i,|f i|↔(∀i,0≤f i)∨(∀i,f i≤0):=by
  constructor
  · intro H
    by_cases P:0≤∑i,f i
    · left
      rw [abs_of_nonneg P] at H
      have E:(∑i,f i)=∑i,|f i|:=H
      have A:∀i∈(univ:Finset T),f i≤|f i|:=fun i _=>le_abs_self _
      have B:∀i∈(univ:Finset T),f i=|f i|:=(sum_eq_sum_iff_of_le A).mp E
      intro i
      rw [B i (mem_univ i)]
      exact abs_nonneg _
    · right
      rw [abs_of_neg (lt_of_not_ge P),←sum_neg_distrib] at H
      have A:∀i∈(univ:Finset T),-f i≤|f i|:=fun i _=>neg_le_abs _
      have B:∀i∈(univ:Finset T),-f i=|f i|:=(sum_eq_sum_iff_of_le A).mp H
      intro i
      have E:=B i (mem_univ i)
      linarith only [E,abs_nonneg (f i)]
  · rintro (P|P)
    · rw [abs_of_nonneg (sum_nonneg (fun i _=>P i))]
      simp_rw [abs_of_nonneg (P _)]
    · rw [abs_of_nonpos (sum_nonpos (fun i _=>P i)),←sum_neg_distrib]
      simp_rw [abs_of_nonpos (P _)]
#print axioms abs_sum_eq_iff_sign

def dirNorm (c:Fin 4→T)(α:T→Fin 4→ℝ)(v:T):ℝ:=∑x,|direction c α v x|
theorem tv_cost_eq_iff (c:Fin 4→T)(inj:Function.Injective c)(α:T→Fin 4→ℝ)
    (p:T→ℝ)(w:Fin 4→ℝ)(cost:T→ℝ)(K:ℝ)
    (H:∀i,w i = ∑v,p v*α v i)(pn:∀v,0 ≤ p v)
    (A:∀i,α (c i)=basisCoord i)(Z:∀i,cost (c i)=0)
    (B:∀v,(∀i,v≠c i)→(1+∑i,|α v i|)/2≤K*cost v):
    tvDistance p (basisMass c w)=K*(∑v,p v*cost v)↔
      (∀v,0<p v→dirNorm c α v=2*K*cost v)∧
      (∀x,(∀v,0≤p v*direction c α v x)∨(∀v,p v*direction c α v x≤0)):=by
  let f:T→T→ℝ:=fun x v=>p v*direction c α v x
  let S:T→ℝ:=fun x=>|∑v,f x v|
  let R:T→ℝ:=fun x=>∑v,|f x v|
  have D:∀x,S x≤R x:=fun x=>Finset.abs_sum_le_sum_abs _ _
  have E:∀v,p v*dirNorm c α v≤p v*(2*K*cost v):=by
    intro v
    apply mul_le_mul_of_nonneg_left _ (pn v)
    unfold dirNorm
    by_cases h:∃i,v=c i
    · obtain ⟨i,rfl⟩:=h
      simp [direction_basis_zero c α A,Z]
    · have h':∀i,v≠c i:=by intro i E;exact h ⟨i,E⟩
      rw [direction_norm_outside c inj α v h']
      linarith only [B v h']
  have F:∑x,R x=∑v,p v*dirNorm c α v:=by
    unfold R f dirNorm
    simp_rw [abs_mul,abs_of_nonneg (pn _)]
    rw [sum_comm]
    simp_rw [mul_sum]
  have G:∑v,p v*(2*K*cost v)=2*(K*(∑v,p v*cost v)):=by
    rw [←mul_assoc,mul_sum]
    apply sum_congr rfl
    intro v _
    ring
  have TV:tvDistance p (basisMass c w)=(∑x,S x)/2:=by
    unfold tvDistance S f
    simp_rw [direction_reconstruct c α p w H]
  have Dsum:∑x,S x≤∑x,R x:=sum_le_sum (fun x _=>D x)
  have Esum:∑v,p v*dirNorm c α v≤∑v,p v*(2*K*cost v):=sum_le_sum (fun v _=>E v)
  constructor
  · intro Eq
    have DS:∑x,S x=∑x,R x:=by linarith only [TV,Eq,Dsum,Esum,F,G]
    have ES:∑v,p v*dirNorm c α v=∑v,p v*(2*K*cost v):=by linarith only [TV,Eq,Dsum,Esum,F,G]
    constructor
    · intro v pv
      have Eqv:∀v∈(univ:Finset T),p v*dirNorm c α v=p v*(2*K*cost v):=
        (sum_eq_sum_iff_of_le (fun v _=>E v)).mp ES
      exact (mul_left_cancel₀ pv.ne') (Eqv v (mem_univ v))
    · intro x
      have Eqx:∀x∈(univ:Finset T),S x=R x:=(sum_eq_sum_iff_of_le (fun x _=>D x)).mp DS
      exact (abs_sum_eq_iff_sign (f x)).mp (Eqx x (mem_univ x))
  · rintro ⟨Hp,Hs⟩
    have DS:∑x,S x=∑x,R x:=by
      apply sum_congr rfl
      intro x _
      exact (abs_sum_eq_iff_sign (f x)).mpr (Hs x)
    have ES:∑v,p v*dirNorm c α v=∑v,p v*(2*K*cost v):=by
      apply sum_congr rfl
      intro v _
      rcases eq_or_lt_of_le (pn v) with h|h
      · rw [←h,zero_mul,zero_mul]
      · rw [Hp v h]
    linarith only [TV,DS,ES,F,G]

theorem equality_support (c:Fin 4→T)(inj:Function.Injective c)(α:T→Fin 4→ℝ)
    (p:T→ℝ)(w:Fin 4→ℝ)(cost:T→ℝ)(K:ℝ)
    (H:∀i,w i = ∑v,p v*α v i)(pn:∀v,0 ≤ p v)
    (A:∀i,α (c i)=basisCoord i)(Z:∀i,cost (c i)=0)
    (B:∀v,(∀i,v≠c i)→(1+∑i,|α v i|)/2≤K*cost v)
    (Eq:tvDistance p (basisMass c w)=K*(∑v,p v*cost v))
    (v:T)(hv:0<p v)(out:∀i,v≠c i):
    (1+∑i,|α v i|)/2=K*cost v:=by
  have E:=((tv_cost_eq_iff c inj α p w cost K H pn A Z B).mp Eq).1 v hv
  rw [dirNorm,direction_norm_outside c inj α v out] at E
  linarith only [E]
#print axioms tv_cost_eq_iff
#print axioms equality_support
end
end MathProofs.CorrelationGapBlockGridReduction
