import MathProofs.CorrelationGapBlockEndpointBeyond
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open Matrix
open Finset hiding expect
noncomputable section
set_option maxHeartbeats 1500000

def signedReward {T:Type*}[DecidableEq T](c:Fin 4→T)(α:T→Fin 4→ℝ)(σ:Fin 4→ℝ)(x:T):ℝ:=
  if ∃i,x=c i then 0 else (1+∑i,σ i*α x i)/2

/-- Each contact sign mask defines a linear lower bound on TV, and one
of the sixteen masks attains TV for every nonnegative distribution. -/
theorem signed_reward_representation {T:Type*}[Fintype T][DecidableEq T]
    (c:Fin 4→T)(inj:Function.Injective c)(α:T→Fin 4→ℝ)
    (p:T→ℝ)(w:Fin 4→ℝ)
    (pn:∀x,0≤p x)(A:∀i,α (c i)=basisCoord i)
    (H:∀i,w i=∑x,p x*α x i):
    (∀σ:Fin 4→ℝ,(∀i,σ i=1∨σ i= -1)→
        (∑x,p x*signedReward c α σ x)≤tvDistance p (basisMass c w)) ∧
    (∃σ:Fin 4→ℝ,(∀i,σ i=1∨σ i= -1)∧
        tvDistance p (basisMass c w)=∑x,p x*signedReward c α σ x):=by
  classical
  have E (σ:Fin 4→ℝ):∃τ:T→ℝ,
      (∀i,τ (c i)= -σ i)∧(∀x,(∀i,x≠c i)→τ x=1)∧
      (∑x,τ x*(p x-basisMass c w x))/2=∑x,p x*signedReward c α σ x:=by
    let τ:T→ℝ:=fun x=>if hx:∃i,x=c i then -σ (Classical.choose hx) else 1
    have tc:∀i,τ (c i)= -σ i:=by
      intro i
      unfold τ
      have ex:∃j,c i=c j:=⟨i,rfl⟩
      rw [dif_pos ex]
      have h:=Classical.choose_spec ex
      rw [inj h.symm]
    have tout:∀x,(∀i,x≠c i)→τ x=1:=by
      intro x hx
      unfold τ
      rw [dif_neg (fun h=>h.elim (fun i hi=>hx i hi))]
    refine ⟨τ,tc,tout,?_⟩
    simp_rw [direction_reconstruct c α p w H,mul_sum]
    rw [sum_comm]
    simp_rw [show ∀x y,τ y*(p x*direction c α x y)=p x*(direction c α x y*τ y) by intros;ring,←mul_sum,sum_div]
    apply sum_congr rfl
    intro x _
    rw [mul_div_assoc]
    congr 1
    by_cases C:∃i,x=c i
    · obtain ⟨i,rfl⟩:=C
      simp [signedReward,direction_basis_zero c α A]
    · have C':∀i,x≠c i:=fun i h=>C ⟨i,h⟩
      unfold direction
      simp_rw [sub_mul,sum_sub_distrib]
      rw [pointMass_sum_mul,basisMass_weighted_sum,tout x C']
      simp_rw [tc,mul_neg,sum_neg_distrib]
      rw [signedReward,if_neg C]
      congr 1
      simp [sub_neg_eq_add,mul_comm]
  constructor
  · intro σ ss
    obtain ⟨τ,tc,tout,F⟩:=E σ
    rw [←F]
    unfold tvDistance
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply sum_le_sum
    intro x _
    by_cases C:∃i,x=c i
    · obtain ⟨i,rfl⟩:=C
      rw [tc]
      rcases ss i with h|h <;> rw [h] <;> simp only [neg_neg,mul_one,one_mul,neg_mul] <;>
        first | exact le_abs_self _ | simpa using neg_le_abs (p (c i)-basisMass c w (c i))
    · rw [tout x (fun i h=>C ⟨i,h⟩),one_mul]
      exact le_abs_self _
  · let σ:Fin 4→ℝ:=fun i=>if p (c i)≤w i then 1 else -1
    have ss:∀i,σ i=1∨σ i= -1:=by intro i;unfold σ;split_ifs <;> simp
    obtain ⟨τ,tc,tout,F⟩:=E σ
    refine ⟨σ,ss,?_⟩
    rw [←F]
    unfold tvDistance
    congr 1
    apply sum_congr rfl
    intro x _
    by_cases C:∃i,x=c i
    · obtain ⟨i,rfl⟩:=C
      rw [tc,basisMass_eval c inj]
      unfold σ
      split_ifs with h
      · rw [abs_of_nonpos (sub_nonpos.mpr h)]
        ring
      · rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge h))]
        ring
    · have C':∀i,x≠c i:=fun i h=>C ⟨i,h⟩
      rw [tout x C',basisMass_outside c w x C',sub_zero,one_mul,abs_of_nonneg (pn x)]

/-- A signed mask may either obey the endpoint supporting line or
a strict homogeneous bound. The latter is inactive on the specified interval. -/
theorem signed_local_envelope {T:Type*}[Fintype T][DecidableEq T]
    (c:Fin 4→T)(inj:Function.Injective c)(α:T→Fin 4→ℝ)
    (p:T→ℝ)(w:Fin 4→ℝ)
    (pn:∀x,0≤p x)(A:∀i,α (c i)=basisCoord i)
    (H:∀i,w i=∑x,p x*α x i)
    (cost:T→ℝ)(Z:∀i,cost (c i)=0)(j:Fin 4)
    (γ β k:ℝ)(hβ:0≤β)
    (B:∀σ:Fin 4→ℝ,(∀i,σ i=1∨σ i= -1)→
        (∀x,(∀i,x≠c i)→signedReward c α σ x≤γ*cost x+β*α x j)∨
        (∀x,(∀i,x≠c i)→signedReward c α σ x≤k*cost x))
    (near:k*(∑x,p x*cost x)≤γ*(∑x,p x*cost x)+β*w j):
    tvDistance p (basisMass c w)≤γ*(∑x,p x*cost x)+β*w j:=by
  obtain ⟨σ,ss,he⟩:=(signed_reward_representation c inj α p w pn A H).2
  rw [he]
  rcases B σ ss with F|F
  · have V:∀x,p x*signedReward c α σ x≤p x*(γ*cost x+β*α x j):=by
      intro x
      apply mul_le_mul_of_nonneg_left _ (pn x)
      by_cases C:∃i,x=c i
      · obtain ⟨i,rfl⟩:=C
        rw [signedReward,if_pos ⟨i,rfl⟩,Z i,A i]
        have h:0≤basisCoord i j:=by unfold basisCoord;split_ifs <;> norm_num
        simpa using mul_nonneg hβ h
      · exact F x (fun i h=>C ⟨i,h⟩)
    have Q:=sum_le_sum (fun x (_:x∈(Finset.univ:Finset T))=>V x)
    have E:(∑x,p x*(γ*cost x+β*α x j))=
        γ*(∑x,p x*cost x)+β*w j:=by
      rw [H j,mul_sum,mul_sum,←sum_add_distrib]
      apply sum_congr rfl
      intro x _
      ring
    rw [E] at Q
    exact Q
  · have V:∀x,p x*signedReward c α σ x≤p x*(k*cost x):=by
      intro x
      apply mul_le_mul_of_nonneg_left _ (pn x)
      by_cases C:∃i,x=c i
      · obtain ⟨i,rfl⟩:=C
        rw [signedReward,if_pos ⟨i,rfl⟩,Z i,mul_zero]
      · exact F x (fun i h=>C ⟨i,h⟩)
    have Q:=sum_le_sum (fun x (_:x∈(Finset.univ:Finset T))=>V x)
    have E:(∑x,p x*(k*cost x))=k*(∑x,p x*cost x):=by
      rw [mul_sum]
      apply sum_congr rfl
      intro x _
      ring
    rw [E] at Q
    exact Q.trans near

/-- At the equality endpoint, every strictly better homogeneous bound
on a nonmatching sign sector remains better on a nonzero right interval. -/
theorem signed_local_interval (K k γ G0 G:ℝ)
    (hg:0<G0)(hk:k<K)(hγ:γ<K)
    (hG:G0≤G)(hnear:G-G0≤(K-k)*G0/(1+|k-γ|)):
    k*G≤γ*G+(K-γ)*G0:=by
  have hd:0≤G-G0:=sub_nonneg.mpr hG
  have A:0<1+|k-γ|:=by positivity
  have B: (G-G0)*(1+|k-γ|)≤(K-k)*G0:=(le_div_iff₀ A).mp hnear
  have C:=mul_le_mul_of_nonneg_right (le_abs_self (k-γ)) hd
  nlinarith only [B,C,hd]

/-- The two-off-contact law used for a right-neighborhood sharpness
witness; its contact masses are determined by the prescribed moments. -/
def twoRayMass {T:Type*}[DecidableEq T](c:Fin 4→T)(w:Fin 4→ℝ)
    (α:T→Fin 4→ℝ)(v u:T)(t r:ℝ)(x:T):ℝ:=
  basisMass c (fun i=>w i-t*α v i-r*α u i) x+
    t*pointMass v x+r*pointMass u x

theorem twoRay_weighted_sum {T:Type*}[Fintype T][DecidableEq T]
    (c:Fin 4→T)(w:Fin 4→ℝ)(α:T→Fin 4→ℝ)(v u:T)(t r:ℝ)(f:T→ℝ):
    ∑x,twoRayMass c w α v u t r x*f x=
      ∑i,(w i-t*α v i-r*α u i)*f (c i)+t*f v+r*f u:=by
  simp_rw [twoRayMass,add_mul,sum_add_distrib,basisMass_weighted_sum,mul_assoc,←mul_sum,pointMass_sum_mul]

theorem twoRay_realizable {L:ℕ}(hL:1<L)
    (c:Fin 4→SortedGrid L)(hdet:(gridMatrix c).det≠0)
    (w:Fin 4→ℝ)(W:Matrix.vecMul w (gridMatrix c)=momentVector L)
    (v u:SortedGrid L)(t r:ℝ)(ht:0≤t)(hr:0≤r)
    (Hw:∀i,0≤w i-t*gridCoordinate c v i-r*gridCoordinate c u i):
    ∃q:Law (Ground 3 L),IsPI q (fun _=>1/3)∧
      gridProb q=twoRayMass c w (gridCoordinate c) v u t r:=by
  let p:=twoRayMass c w (gridCoordinate c) v u t r
  have P:∀x,0≤p x:=by
    intro x
    unfold p twoRayMass
    apply add_nonneg
    · apply add_nonneg
      · unfold basisMass
        exact sum_nonneg (fun i _=>mul_nonneg (Hw i) (by unfold pointMass;split_ifs <;> norm_num))
      · exact mul_nonneg ht (by unfold pointMass;split_ifs <;> norm_num)
    · exact mul_nonneg hr (by unfold pointMass;split_ifs <;> norm_num)
  have A:∀i,w i=∑x,p x*gridCoordinate c x i:=by
    intro i
    unfold p
    rw [twoRay_weighted_sum]
    simp_rw [gridCoordinate_basis c hdet,basisCoord]
    simp <;> ring
  have M:GridMoments p:=(grid_coordinate_moment_relation c hdet p w W).mpr A
  exact gridMoments_realize hL p P M

theorem twoRay_signed_value {T:Type*}[Fintype T][DecidableEq T]
    (c:Fin 4→T)(w:Fin 4→ℝ)(α:T→Fin 4→ℝ)(v u:T)(t r:ℝ)
    (σ:Fin 4→ℝ):
    ∑x,twoRayMass c w α v u t r x*signedReward c α σ x=
      t*signedReward c α σ v+r*signedReward c α σ u:=by
  rw [twoRay_weighted_sum]
  have Z:∀i,signedReward c α σ (c i)=0:=by
    intro i
    rw [signedReward,if_pos ⟨i,rfl⟩]
  simp [Z]

/-- Moving from the endpoint along a two-point direction preserves equality
in the affine bound, provided the two off-contact points saturate its dual. -/
theorem twoRay_affine_identity (a b cv cu zv zu T r γ β:ℝ)
    (ha:0<a)(Hv:zv=γ*cv+β*a)(Hu:zu=γ*cu+β*b):
    let t:=T-r*b/a
    t*zv+r*zu=γ*(t*cv+r*cu)+β*(T*a):=by
  dsimp only
  rw [Hv,Hu]
  field_simp [ha.ne'] <;> ring

#print axioms twoRay_realizable
#print axioms twoRay_signed_value
#print axioms twoRay_affine_identity
#print axioms signed_local_envelope
#print axioms signed_local_interval
#print axioms signed_reward_representation
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly
