import MathProofs.CorrelationGapBlockGridCertificate
namespace MathProofs.CorrelationGapBlockGridReduction
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockThreeSharp
open MathProofs.CorrelationGapBlockThreeLattice
open Finset hiding expect
noncomputable section
set_option maxHeartbeats 1500000

def rawVec {L:ℕ}(S:Bundle (Ground 3 L))(i:Fin 3):ℝ:=blockCount S i
theorem blockCount_le {L:ℕ}(S:Bundle (Ground 3 L))(i:Fin 3):blockCount S i≤L:=by
  unfold blockCount
  exact le_trans (Finset.card_filter_le _ _) (by simp)

theorem rawVec_center {L:ℕ}(hL:0<L)(S:Bundle (Ground 3 L))(i:Fin 3):
    rawVec S i=(L:ℝ)*(centeredOcc S i+1/3):=by
  have P:(L:ℝ)≠0:=by exact_mod_cast hL.ne'
  unfold rawVec centeredOcc
  rw [occupancy_blockCount]
  field_simp [P];ring

def exactGridValue (L:ℕ)(z:Coeff):ℝ:=
  2/3+(z.a+z.b*L+z.c*((L:ℝ)^2+2*L)/3+z.d*(L:ℝ)^2/3)/(z.e*(L:ℝ)^3)

theorem rawResidual_expect {L:ℕ}(hL:0<L)(z:Coeff)(q:Law (Ground 3 L))
    (hq:IsPI q (fun _=>1/3)):
    expect q (fun S=>z.R (rawVec S 0) (rawVec S 1) (rawVec S 2)) =
      z.a+z.b*L+z.c*((L:ℝ)^2+2*L)/3+z.d*(L:ℝ)^2/3
      - z.e*(L:ℝ)^3*(expect q coverage-2/3):=by
  have E: (fun S:Bundle (Ground 3 L)=>z.R (rawVec S 0) (rawVec S 1) (rawVec S 2))=
    (fun S=> z.a+z.b*L+z.c*(L:ℝ)^2/3+z.d*(L:ℝ)^2/3-z.e*(L:ℝ)^3/27+
     (z.b*L+(2/3)*z.c*(L:ℝ)^2+(2/3)*z.d*(L:ℝ)^2-z.e*(L:ℝ)^3/9)*
        sum3 (fun i=>centeredOcc S i)+
     (z.c*(L:ℝ)^2)*sq3 (fun i=>centeredOcc S i)+
     (z.d*(L:ℝ)^2-z.e*(L:ℝ)^3/3)*cross3 (fun i=>centeredOcc S i)-
     (z.e*(L:ℝ)^3)*thirdOcc S):=by
    funext S;unfold Coeff.R poly sum3 sq3 cross3 thirdOcc
    simp_rw [rawVec_center hL];ring
  have A:=MathProofs.CorrelationGapBlockThreeExactDual.expect_sum3_centered hL q hq
  have B:=MathProofs.CorrelationGapBlockThreeExactDual.expect_sq3_centered hL q hq
  have C:=MathProofs.CorrelationGapBlockThreeExactDual.expect_cross3_centered hL q hq
  have D:=coverage_third_expect hL q hq
  rw [E,expect_fn_sub,expect_fn_add,expect_fn_add,expect_fn_add,
    expect_fn_const q _ hq.toHasMarginals,expect_fn_scale,expect_fn_scale,expect_fn_scale,expect_fn_scale,A,B,C]
  have P:(L:ℝ)≠0:=by exact_mod_cast hL.ne'
  rw [D]
  field_simp [P]
  <;> ring

theorem grid_upper {L:ℕ}(hL:0<L)(z:Coeff)(he:0<z.e)
    (H:∀ i k l:ℕ,i≤L→k≤L→l≤L→0≤z.R i k l)
    (q:Law (Ground 3 L))(hq:IsPI q (fun _=>1/3)):
    expect q coverage≤exactGridValue L z:=by
  have A:0≤expect q (fun S=>z.R (rawVec S 0) (rawVec S 1) (rawVec S 2)):=by
    unfold expect
    apply sum_nonneg
    intro S _
    apply mul_nonneg (hq.nonneg S)
    exact H _ _ _ (blockCount_le S 0) (blockCount_le S 1) (blockCount_le S 2)
  rw [rawResidual_expect hL z q hq] at A
  have P:0<z.e*(L:ℝ)^3:=by positivity
  unfold exactGridValue
  have V:expect q coverage-2/3 ≤ (z.a+z.b*L+z.c*((L:ℝ)^2+2*L)/3+z.d*(L:ℝ)^2/3)/(z.e*(L:ℝ)^3):=by
    apply (le_div_iff₀ P).2
    nlinarith only [A]
  linarith only [V]

def countOrbitSeed {L:ℕ}(counts:Fin 4→Fin 3→ℕ)(v:Fin 4×Fin 3):Bundle (Ground 3 L):=
  countSeed (fun i=>counts v.1 (i+v.2))
def countOrbitWeight (w:Fin 4→ℝ)(v:Fin 4×Fin 3):ℝ:=w v.1/3
def countOrbitLaw {L:ℕ}(counts:Fin 4→Fin 3→ℕ)(w:Fin 4→ℝ):Law (Ground 3 L):=
  orbitMixture (countOrbitWeight w) (countOrbitSeed counts)

def normalizedCount (L:ℕ)(counts:Fin 4→Fin 3→ℕ)(v:Fin 4)(i:Fin 3):ℝ:=
  (counts v i:ℝ)/(L:ℝ)

theorem countOrbit_occ {L:ℕ}(counts:Fin 4→Fin 3→ℕ)(hc:∀ v i,counts v i≤L)
    (v:Fin 4×Fin 3)(i:Fin 3):
    occupancy (countOrbitSeed (L:=L) counts v) i=normalizedCount L counts v.1 (i+v.2):=by
  unfold countOrbitSeed normalizedCount
  exact occupancy_countSeed _ i (hc _ _)

theorem countOrbit_PI {L:ℕ}(hL:1<L)(counts:Fin 4→Fin 3→ℕ)(hc:∀ v i,counts v i≤L)
    (w:Fin 4→ℝ)(hw:∀ v,0≤w v)(hm:∑v,w v=1)
    (ha:∑v,w v*sum3 (normalizedCount L counts v)=1)
    (hb:∑v,w v*sq3 (normalizedCount L counts v)=1/3+2/(3*(L:ℝ)))
    (hcross:∑v,w v*cross3 (normalizedCount L counts v)=1/3):
    IsPI (countOrbitLaw (L:=L) counts w) (fun _=>1/3):=by
  let x:=normalizedCount L counts
  have N:∀v:Fin 4×Fin 3,0≤countOrbitWeight w v:=fun v=>div_nonneg (hw v.1) (by norm_num)
  have M:∑v,countOrbitWeight w v=1:=by
    unfold countOrbitWeight
    rw [Fintype.sum_prod_type]
    simp [Fin.sum_univ_succ] at hm ⊢
    linarith only [hm]
  unfold countOrbitLaw
  refine mixture_PI hL (countOrbitWeight w) (countOrbitSeed counts) (1/3) N M ?_ ?_ ?_
  · intro i
    simp_rw [countOrbit_occ counts hc]
    rw [Fintype.sum_prod_type]
    change (∑v:Fin 4,∑j:Fin 3,w v/3*x v (i+j))=1/3
    have H:∀v:Fin 4,∑j:Fin 3,w v/3*x v (i+j)=w v/3*sum3 (x v):=by
      intro v;simpa using cyclic_raw_first (x v) (w v) 0 i
    simp_rw [H]
    have E:∑v,w v/3*sum3 (x v)=(1/3)*(∑v,w v*sum3 (x v)):=by
      rw [mul_sum];apply sum_congr rfl;intro v _;ring
    rw [E,ha];ring
  · intro i
    simp_rw [countOrbit_occ counts hc]
    rw [Fintype.sum_prod_type]
    change (∑v:Fin 4,∑j:Fin 3,w v/3*(x v (i+j))^2)=_
    have H:∀v:Fin 4,∑j:Fin 3,w v/3*(x v (i+j))^2=w v/3*sq3 (x v):=by
      intro v;simpa using cyclic_raw_second (x v) (w v) 0 i
    simp_rw [H]
    have E:∑v,w v/3*sq3 (x v)=(1/3)*(∑v,w v*sq3 (x v)):=by
      rw [mul_sum];apply sum_congr rfl;intro v _;ring
    rw [E,hb];ring
  · intro i j ij
    simp_rw [countOrbit_occ counts hc]
    rw [Fintype.sum_prod_type]
    change (∑v:Fin 4,∑k:Fin 3,w v/3*x v (i+k)*x v (j+k))=_
    have H:∀v:Fin 4,∑k:Fin 3,w v/3*x v (i+k)*x v (j+k)=w v/3*cross3 (x v):=by
      intro v;simpa using cyclic_raw_cross (x v) (w v) 0 i j ij
    simp_rw [H]
    have E:∑v,w v/3*cross3 (x v)=(1/3)*(∑v,w v*cross3 (x v)):=by
      rw [mul_sum];apply sum_congr rfl;intro v _;ring
    rw [E,hcross];ring

theorem countOrbit_raw {L:ℕ}(hL:0<L)(counts:Fin 4→Fin 3→ℕ)(hc:∀ v i,counts v i≤L)
    (v:Fin 4×Fin 3)(i:Fin 3):
    rawVec (countOrbitSeed (L:=L) counts v) i=counts v.1 (i+v.2):=by
  have E:=countOrbit_occ counts hc v i
  rw [occupancy_blockCount] at E
  unfold normalizedCount at E
  have P:(L:ℝ)≠0:=by exact_mod_cast hL.ne'
  unfold rawVec
  exact (div_left_inj' P).mp E

theorem countOrbit_residual_zero {L:ℕ}(hL:0<L)(z:Coeff)
    (counts:Fin 4→Fin 3→ℕ)(hc:∀v i,counts v i≤L)(w:Fin 4→ℝ)
    (hz:∀v,z.R (counts v 0) (counts v 1) (counts v 2)=0):
    expect (countOrbitLaw (L:=L) counts w) (fun S=>z.R (rawVec S 0) (rawVec S 1) (rawVec S 2))=0:=by
  unfold countOrbitLaw
  rw [mixture_expect]
  apply Finset.sum_eq_zero
  intro v _
  rw [orbit_expect_const]
  · simp_rw [countOrbit_raw hL counts hc]
    have E:=hz v.1
    have Z:z.R (counts v.1 (0+v.2)) (counts v.1 (1+v.2)) (counts v.1 (2+v.2))=0:=by
      rcases v with ⟨v,k⟩
      fin_cases k <;> simp [Coeff.R,poly,show (1:Fin 3)+2=0 from by decide,show (2:Fin 3)+1=0 from by decide,show (2:Fin 3)+2=1 from by decide,show (1:Fin 3)+1=2 from by decide] at E ⊢ <;> nlinarith only [E]
    rw [Z,mul_zero]
  · intro σ
    -- use occupancy equality to get raw counts
    have E:∀i:Fin 3,rawVec (relabel (countOrbitSeed (L:=L) counts v) σ) i=
      rawVec (countOrbitSeed (L:=L) counts v) i:=by
      intro i
      rw [rawVec_center hL,rawVec_center hL]
      unfold centeredOcc
      rw [occupancy_relabel]
    simp_rw [E]

def countRaw (counts:Fin 4→Fin 3→ℕ)(v:Fin 4)(i:Fin 3):ℝ:=counts v i

structure RawMassCert (L:ℕ)(counts:Fin 4→Fin 3→ℕ)(w:Fin 4→ℝ)(W:ℝ):Prop where
  size : 1<L
  count_le : ∀v i, counts v i≤L
  weights_nonneg : ∀v,0≤w v
  mass_positive : 0<W
  mass_sum : ∑v,w v=W
  sums : ∑v,w v*sum3 (countRaw counts v)=W*L
  squares : ∑v,w v*sq3 (countRaw counts v)=W*((L:ℝ)^2+2*L)/3
  crosses : ∑v,w v*cross3 (countRaw counts v)=W*(L:ℝ)^2/3

theorem normalized_mass_PI {L:ℕ}{counts:Fin 4→Fin 3→ℕ}{w:Fin 4→ℝ}{W:ℝ}
    (H:RawMassCert L counts w W):
    IsPI (countOrbitLaw (L:=L) counts (fun v=>w v/W)) (fun _=>1/3):=by
  have P:(L:ℝ)≠0:=by exact_mod_cast (show L≠0 from by have T:=H.size;omega)
  have Wn:=H.mass_positive.ne'
  refine countOrbit_PI H.size counts H.count_le (fun v=>w v/W)
    (fun v=>div_nonneg (H.weights_nonneg v) (le_of_lt H.mass_positive)) ?_ ?_ ?_ ?_
  · rw [←sum_div,H.mass_sum,div_self Wn]
  · have E:∀v:Fin 4,w v/W*sum3 (normalizedCount L counts v)=
      (w v*sum3 (countRaw counts v))/(W*L):=by
      intro v;unfold sum3 normalizedCount countRaw;field_simp [P,Wn] <;> ring <;> simp
    simp_rw [E];rw [←sum_div,H.sums,div_self (mul_ne_zero Wn P)]
  · have E:∀v:Fin 4,w v/W*sq3 (normalizedCount L counts v)=
      (w v*sq3 (countRaw counts v))/(W*(L:ℝ)^2):=by
      intro v;unfold sq3 normalizedCount countRaw;field_simp [P,Wn] <;> ring <;> simp
    simp_rw [E];rw [←sum_div,H.squares];field_simp [P,Wn] <;> ring <;> simp
  · have E:∀v:Fin 4,w v/W*cross3 (normalizedCount L counts v)=
      (w v*cross3 (countRaw counts v))/(W*(L:ℝ)^2):=by
      intro v;unfold cross3 normalizedCount countRaw;field_simp [P,Wn] <;> ring <;> simp
    simp_rw [E];rw [←sum_div,H.crosses];field_simp [P,Wn] <;> ring <;> simp

theorem exact_from_grid_mass {L:ℕ}{z:Coeff}
    (he:0<z.e)(hg:∀i k l:ℕ,i≤L→k≤L→l≤L→0≤z.R i k l)
    {counts:Fin 4→Fin 3→ℕ}{w:Fin 4→ℝ}{W:ℝ}(H:RawMassCert L counts w W)
    (hz:∀v,z.R (counts v 0) (counts v 1) (counts v 2)=0):
    threeOpt L=exactGridValue L z:=by
  have Lp:0<L:=by have T:=H.size;omega
  let q:=countOrbitLaw (L:=L) counts (fun v=>w v/W)
  have hq:IsPI q (fun _=>1/3):=normalized_mass_PI H
  have E:=countOrbit_residual_zero Lp z counts H.count_le (fun v=>w v/W) hz
  change expect q _=0 at E
  rw [rawResidual_expect Lp z q hq] at E
  have K:0<z.e*(L:ℝ)^3:=by positivity
  have Eq:expect q coverage=exactGridValue L z:=by
    unfold exactGridValue
    have V:expect q coverage-2/3=(z.a+z.b*L+z.c*((L:ℝ)^2+2*L)/3+z.d*(L:ℝ)^2/3)/(z.e*(L:ℝ)^3):=by
      apply (eq_div_iff K.ne').2
      nlinarith only [E]
    linarith only [V]
  have M:expect q coverage∈threeValues L:=⟨q,hq,rfl⟩
  have B:∀v∈threeValues L,v≤exactGridValue L z:=by
    rintro v ⟨p,hp,rfl⟩
    exact grid_upper Lp z he hg p hp
  unfold threeOpt
  apply le_antisymm (csSup_le ⟨_,M⟩ B)
  rw [←Eq]
  exact le_csSup ⟨_,B⟩ M

#print axioms normalized_mass_PI
#print axioms exact_from_grid_mass
#print axioms rawResidual_expect
#print axioms grid_upper
#print axioms countOrbit_PI
#print axioms countOrbit_residual_zero
end
end MathProofs.CorrelationGapBlockGridReduction
