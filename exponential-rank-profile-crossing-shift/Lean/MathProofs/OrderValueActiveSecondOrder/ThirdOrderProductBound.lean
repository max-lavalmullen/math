import MathProofs.OrderValueSureSymmetry.GroupRefinedGap
namespace OrderValue
namespace HeterogeneousSure
open Finset
noncomputable section
set_option maxHeartbeats 1500000
variable {α:Type*}[DecidableEq α]

def subsetProduct (z:α→ℝ)(T:Finset α):ℝ:=∏ i∈T,z i

/-- A lower bound on the next available mean yields a multiplicative
lower bound on the subset product, by exact deletion incidence. -/
theorem subset_product_step (U:Finset α)(r:ℕ)(hr:r+1≤U.card)(z:α→ℝ)(p:ℝ)
    (z0:∀ i∈U,0≤z i)
    (h:∀ T∈U.powersetCard r,p*((U.card-r:ℕ):ℝ)≤∑ i∈U\T,z i):
    p*subsetAvg U r (subsetProduct z)≤subsetAvg U (r+1) (subsetProduct z):=by
  let f:=subsetProduct z
  have E:=sum_delete_incidence_weighted U r (fun T i=>f T*z i)
  have L:(∑ T∈U.powersetCard (r+1),∑ i∈T,f (T.erase i)*z i)=
      ((r+1:ℕ):ℝ)*(∑ T∈U.powersetCard (r+1),f T):=by
    calc
      _=∑ T∈U.powersetCard (r+1),((r+1:ℕ):ℝ)*f T:=by
        apply sum_congr rfl;intro T hT
        obtain ⟨sub,card⟩:=mem_powersetCard.mp hT
        calc
          _=∑ i∈T,f T:=by apply sum_congr rfl;intro i hi;exact prod_erase_mul T z hi
          _=_:=by rw [sum_const,nsmul_eq_mul,card]
      _=_:=by rw [←mul_sum]
  have R: p*((U.card-r:ℕ):ℝ)*(∑ T∈U.powersetCard r,f T)≤
      ∑ T∈U.powersetCard r,∑ i∈U\T,f T*z i:=by
    rw [mul_sum]
    apply sum_le_sum;intro T hT
    have H:=h T hT
    have fn:0≤f T:=prod_nonneg (fun i hi=>z0 i ((mem_powersetCard.mp hT).1 hi))
    have J:=mul_le_mul_of_nonneg_left H fn
    rw [←mul_sum]
    nlinarith only [J]
  rw [←E,L] at R
  let a:ℝ:=U.card.choose (r+1)
  let b:ℝ:=U.card.choose r
  let c:ℝ:=((r+1:ℕ):ℝ)
  let d:ℝ:=((U.card-r:ℕ):ℝ)
  have ap:0<a:=by dsimp [a];exact_mod_cast Nat.choose_pos hr
  have bp:0<b:=by dsimp [b];exact_mod_cast Nat.choose_pos (show r≤U.card by omega)
  have cp:0<c:=by positivity
  have K:a*c=b*d:=by dsimp [a,b,c,d];exact_mod_cast Nat.choose_succ_right_eq U.card r
  change p*d*(∑ T∈U.powersetCard r,f T)≤c*(∑ T∈U.powersetCard (r+1),f T) at R
  unfold subsetAvg
  change p*((∑ T∈U.powersetCard r,f T)/b)≤(∑ T∈U.powersetCard (r+1),f T)/a
  rw [←mul_div_assoc]
  apply (div_le_div_iff₀ bp ap).mpr
  apply (mul_le_mul_right cp).mp
  have V:=mul_le_mul_of_nonneg_right R bp.le
  have E1:=congrArg (fun x:ℝ=>x*p*(∑ T∈U.powersetCard r,f T)) K
  nlinarith only [V,E1]

/-- Every sample without replacement of at most k labels has product mean
at least (full mean minus k/(m-k)) to the sample size, whenever this
lower mean is nonnegative. No asymptotic or distribution assumptions. -/
theorem subset_product_lower (U:Finset α)(z:α→ℝ)(k:ℕ)(km:k<U.card)
    (z0:∀ i∈U,0≤z i)(z1:∀ i∈U,z i≤1)
    (p:ℝ)(p0:0≤p)(hp:p=average z U-(k:ℝ)/((U.card:ℝ)-(k:ℝ))):
    ∀ r≤k,p^r≤subsetAvg U r (subsetProduct z):=by
  have mp:0<(U.card:ℝ):=by exact_mod_cast (show 0<U.card by omega)
  let a:=average z U
  have a0:0≤a:=average_nonneg z U z0
  have M:(U.card:ℝ)*a=∑ i∈U,z i:=by dsimp [a,average];field_simp <;> ring
  have kp:0<(U.card:ℝ)-(k:ℝ):=sub_pos.mpr (by exact_mod_cast km)
  intro r rk
  induction r with
  | zero=>simp [subsetAvg_zero,subsetProduct]
  | succ r ih=>
    have rr:r+1≤U.card:=by omega
    have I:=subset_product_step U r rr z p z0 (by
      intro T hT
      obtain ⟨sub,card⟩:=mem_powersetCard.mp hT
      have A:(∑ i∈T,z i)≤(r:ℝ):=by
        calc
          _≤∑ i∈T,(1:ℝ):=sum_le_sum (fun i hi=>z1 i (sub hi))
          _=_:=by simp [card]
      have E:=sum_sdiff (f:=z) sub
      have K: (k:ℝ)/((U.card:ℝ)-(k:ℝ))*((U.card:ℝ)-(r:ℝ))≥k:=by
        have J:(k:ℝ)/((U.card:ℝ)-(k:ℝ))*((U.card:ℝ)-(k:ℝ))=k:=by field_simp
        calc
          _≥(k:ℝ)/((U.card:ℝ)-(k:ℝ))*((U.card:ℝ)-(k:ℝ)):=by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            have H:(r:ℝ)≤k:=by exact_mod_cast (show r≤k by omega)
            linarith
          _=_:=J
      have rcast:((U.card-r:ℕ):ℝ)=(U.card:ℝ)-(r:ℝ):=Nat.cast_sub (by omega)
      rw [rcast,hp]
      change (a-(k:ℝ)/((U.card:ℝ)-(k:ℝ)))*((U.card:ℝ)-(r:ℝ))≤_
      have R:(r:ℝ)≤k:=by exact_mod_cast (show r≤k by omega)
      have V:0≤(r:ℝ)*a:=by positivity
      nlinarith only [A,E,M,K,R,V])
    have IH:=mul_le_mul_of_nonneg_left (ih (by omega)) p0
    rw [pow_succ,mul_comm]
    exact IH.trans I

/-- An elementary product dominates the maximum shortfall for bounded
nonnegative values; equality is possible for a two-level population. -/
theorem top_le_product_bound (U T:Finset α)(y:α→NNReal)(M:ℝ)(Mp:0<M)(sub:T⊆U)
    (ym:∀ i∈U,(y i:ℝ)≤M):
    top y T≤M*(1-subsetProduct (fun i=>1-(y i:ℝ)/M) T):=by
  let z (i:α):ℝ:=1-(y i:ℝ)/M
  have z0:∀ i∈T,0≤z i:=by
    intro i hi;dsimp [z]
    apply sub_nonneg.mpr
    exact (div_le_one Mp).mpr (ym i (sub hi))
  have z1:∀ i∈T,z i≤1:=by intro i hi;dsimp [z];apply sub_le_self;positivity
  have prod1:∀ S⊆T,∏ i∈S,z i≤1:=by
    intro S ss
    exact prod_le_one (fun i hi=>z0 i (ss hi)) (fun i hi=>z1 i (ss hi))
  have T1:=prod1 T Subset.rfl
  apply top_le y (mul_nonneg Mp.le (sub_nonneg.mpr T1))
  intro i hi
  have E:=prod_erase_mul T z hi
  have L:∏ j∈T.erase i,z j≤1:=prod1 _ (erase_subset _ _)
  have Z:=mul_le_mul_of_nonneg_right L (z0 i hi)
  rw [E,one_mul] at Z
  change subsetProduct z T≤z i at Z
  have I:(y i:ℝ)=M*(1-z i):=by dsimp [z];field_simp <;> ring
  rw [I]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left Z 1) Mp.le

#print axioms subset_product_step
#print axioms subset_product_lower
#print axioms top_le_product_bound
end
end HeterogeneousSure
end OrderValue
