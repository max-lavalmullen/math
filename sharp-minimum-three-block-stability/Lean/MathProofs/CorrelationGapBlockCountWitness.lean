import MathProofs.CorrelationGapBlockCountLaw
namespace MathProofs.CorrelationGapBlockGridReduction
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open Finset hiding expect
noncomputable section
set_option maxHeartbeats 1500000

theorem sortTriple_cyc (a b c:ℕ):sortTriple b c a=sortTriple a b c:=by
  unfold sortTriple
  split_ifs <;> simp_all <;> omega
theorem sortedCounts_relabel {L:ℕ}(hL:0 < L)(S:Bundle (Ground 3 L))(σ:Relabel 3 L):
    sortedBlockCounts (relabel S σ)=sortedBlockCounts S:=by
  have P:(L:ℝ)≠0:=by exact_mod_cast hL.ne'
  have E:∀i:Fin 3,blockCount (relabel S σ) i=blockCount S i:=by
    intro i
    have H:=occupancy_relabel S σ i
    rw [occupancy_blockCount,occupancy_blockCount] at H
    exact_mod_cast (div_left_inj' P).mp H
  simp [sortedBlockCounts,E]
theorem sortedCount_seed {L:ℕ}(hL:0 < L)(counts:Fin 4→Fin 3→ℕ)
    (hc:∀v i,counts v i ≤ L)(v:Fin 4×Fin 3):
    sortedBlockCounts (countOrbitSeed (L:=L) counts v)=sortTriple (counts v.1 0) (counts v.1 1) (counts v.1 2):=by
  have E:∀i:Fin 3,blockCount (countOrbitSeed (L:=L) counts v) i=counts v.1 (i+v.2):=by
    intro i
    have H:=countOrbit_raw hL counts hc v i
    unfold rawVec at H
    exact_mod_cast H
  unfold sortedBlockCounts
  simp_rw [E]
  rcases v with ⟨v,j⟩
  fin_cases j
  · rfl
  · exact sortTriple_cyc _ _ _
  · exact (sortTriple_cyc _ _ _).trans (sortTriple_cyc _ _ _)
theorem countTypeMass_as_expect {L:ℕ}(q:Law (Ground 3 L))(x:Triple):
    countTypeMass q x=expect q (fun S=>if sortedBlockCounts S=x then 1 else 0):=by
  unfold countTypeMass expect
  apply sum_congr rfl
  intro S _
  split_ifs <;> simp_all
theorem countOrbit_typeMass {L:ℕ}(hL:0 < L)(counts:Fin 4→Fin 3→ℕ)
    (hc:∀v i,counts v i ≤ L)(w:Fin 4→ℝ)(x:Triple):
    countTypeMass (countOrbitLaw (L:=L) counts w) x=
    ∑v,if sortTriple (counts v 0) (counts v 1) (counts v 2)=x then w v else 0:=by
  rw [countTypeMass_as_expect]
  unfold countOrbitLaw
  rw [mixture_expect]
  have C:∀v:Fin 4×Fin 3,expect (orbitLaw (countOrbitSeed (L:=L) counts v))
      (fun S=>if sortedBlockCounts S=x then 1 else 0)=
      (if sortTriple (counts v.1 0) (counts v.1 1) (counts v.1 2)=x then 1 else 0):=by
    intro v
    rw [orbit_expect_const]
    · rw [sortedCount_seed hL counts hc v]
    · intro σ
      rw [sortedCounts_relabel hL]
  simp_rw [C]
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro v _
  unfold countOrbitWeight
  simp [Fin.sum_univ_succ]
  split_ifs <;> ring

theorem countOrbit_attains {L:ℕ}{z:Coeff}
    (he:0 < z.e){counts:Fin 4→Fin 3→ℕ}{w:Fin 4→ℝ}{W:ℝ}(H:RawMassCert L counts w W)
    (hz:∀v,z.R (counts v 0) (counts v 1) (counts v 2)=0):
    expect (countOrbitLaw (L:=L) counts (fun v=>w v/W)) coverage=exactGridValue L z:=by
  have Lp:0 < L:=by have T:=H.size;omega
  let q:=countOrbitLaw (L:=L) counts (fun v=>w v/W)
  have hq:IsPI q (fun _=>1/3):=normalized_mass_PI H
  have E:=countOrbit_residual_zero Lp z counts H.count_le (fun v=>w v/W) hz
  change expect q _=0 at E
  rw [rawResidual_expect Lp z q hq] at E
  have K:0<z.e*(L:ℝ)^3:=by positivity
  unfold exactGridValue
  have V:expect q coverage-2/3=(z.a+z.b*L+z.c*((L:ℝ)^2+2*L)/3+z.d*(L:ℝ)^2/3)/(z.e*(L:ℝ)^3):=by
    apply (eq_div_iff K.ne').2
    nlinarith only [E]
  linarith only [V]

def mixLaw {L:ℕ}(t:ℝ)(q p:Law (Ground 3 L)):Law (Ground 3 L):=fun S=>(1-t)*q S+t*p S
theorem mix_expect {L:ℕ}(t:ℝ)(q p:Law (Ground 3 L))(f:Bundle (Ground 3 L)→ℝ):
    expect (mixLaw t q p) f=(1-t)*expect q f+t*expect p f:=by
  unfold expect mixLaw
  rw [mul_sum,mul_sum,←sum_add_distrib]
  apply sum_congr rfl;intro S _;ring
theorem mix_PI {L:ℕ}(t:ℝ)(q p:Law (Ground 3 L))(hq:IsPI q (fun _=>1/3))(hp:IsPI p (fun _=>1/3))(ht:0 ≤ t)(hT:t ≤ 1):
    IsPI (mixLaw t q p) (fun _=>1/3):=by
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro S
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hT) (hq.nonneg S)) (mul_nonneg ht (hp.nonneg S))
  · rw [←expect_const_one,mix_expect,expect_const_one,expect_const_one,hq.mass,hp.mass]
    ring
  · intro i
    unfold marginal
    rw [mix_expect]
    change (1-t)*marginal q i+t*marginal p i=_
    rw [hq.first,hp.first]
    ring
  · intro i j ij
    unfold pairMoment
    rw [mix_expect]
    change (1-t)*pairMoment q i j+t*pairMoment p i j=_
    rw [hq.pair i j ij,hp.pair i j ij]
    ring
theorem mix_typeMass {L:ℕ}(t:ℝ)(q p:Law (Ground 3 L))(x:Triple):
    countTypeMass (mixLaw t q p) x=(1-t)*countTypeMass q x+t*countTypeMass p x:=by
  simp only [countTypeMass_as_expect,mix_expect]
#print axioms countOrbit_typeMass
#print axioms countOrbit_attains
#print axioms mix_PI
#print axioms mix_typeMass
end
end MathProofs.CorrelationGapBlockGridReduction
