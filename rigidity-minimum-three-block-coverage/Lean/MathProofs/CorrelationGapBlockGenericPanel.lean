import MathProofs.CorrelationGapBlockCountWitness
namespace MathProofs.CorrelationGapBlockGridReduction.Panel
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockThreeSharp
open MathProofs.CorrelationGapBlockThreeLattice
open Finset hiding expect
noncomputable section
set_option maxHeartbeats 1500000
variable {I:Type*}[Fintype I]

def countOrbitSeed {L:ℕ}(counts:I→Fin 3→ℕ)(v:I×Fin 3):Bundle (Ground 3 L):=
  countSeed (fun i=>counts v.1 (i+v.2))
def countOrbitWeight (w:I→ℝ)(v:I×Fin 3):ℝ:=w v.1/3
def countOrbitLaw {L:ℕ}(counts:I→Fin 3→ℕ)(w:I→ℝ):Law (Ground 3 L):=
  orbitMixture (countOrbitWeight w) (countOrbitSeed counts)

def normalizedCount (L:ℕ)(counts:I→Fin 3→ℕ)(v:I)(i:Fin 3):ℝ:=
  (counts v i:ℝ)/(L:ℝ)

theorem countOrbit_occ {L:ℕ}(counts:I→Fin 3→ℕ)(hc:∀ v i,counts v i≤L)
    (v:I×Fin 3)(i:Fin 3):
    occupancy (countOrbitSeed (L:=L) counts v) i=normalizedCount L counts v.1 (i+v.2):=by
  unfold countOrbitSeed normalizedCount
  exact occupancy_countSeed _ i (hc _ _)

theorem countOrbit_PI {L:ℕ}(hL:1<L)(counts:I→Fin 3→ℕ)(hc:∀ v i,counts v i≤L)
    (w:I→ℝ)(hw:∀ v,0≤w v)(hm:∑v,w v=1)
    (ha:∑v,w v*sum3 (normalizedCount L counts v)=1)
    (hb:∑v,w v*sq3 (normalizedCount L counts v)=1/3+2/(3*(L:ℝ)))
    (hcross:∑v,w v*cross3 (normalizedCount L counts v)=1/3):
    IsPI (countOrbitLaw (L:=L) counts w) (fun _=>1/3):=by
  let x:=normalizedCount L counts
  have N:∀v:I×Fin 3,0≤countOrbitWeight w v:=fun v=>div_nonneg (hw v.1) (by norm_num)
  have M:∑v,countOrbitWeight w v=1:=by
    unfold countOrbitWeight
    rw [Fintype.sum_prod_type]
    have E:∀v:I,∑j:Fin 3,w v/3=w v:=by intro v;simp;ring
    simp_rw [E]
    exact hm
  unfold countOrbitLaw
  refine mixture_PI hL (countOrbitWeight w) (countOrbitSeed counts) (1/3) N M ?_ ?_ ?_
  · intro i
    simp_rw [countOrbit_occ counts hc]
    rw [Fintype.sum_prod_type]
    change (∑v:I,∑j:Fin 3,w v/3*x v (i+j))=1/3
    have H:∀v:I,∑j:Fin 3,w v/3*x v (i+j)=w v/3*sum3 (x v):=by
      intro v;simpa using cyclic_raw_first (x v) (w v) 0 i
    simp_rw [H]
    have E:∑v,w v/3*sum3 (x v)=(1/3)*(∑v,w v*sum3 (x v)):=by
      rw [mul_sum];apply sum_congr rfl;intro v _;ring
    rw [E,ha];ring
  · intro i
    simp_rw [countOrbit_occ counts hc]
    rw [Fintype.sum_prod_type]
    change (∑v:I,∑j:Fin 3,w v/3*(x v (i+j))^2)=_
    have H:∀v:I,∑j:Fin 3,w v/3*(x v (i+j))^2=w v/3*sq3 (x v):=by
      intro v;simpa using cyclic_raw_second (x v) (w v) 0 i
    simp_rw [H]
    have E:∑v,w v/3*sq3 (x v)=(1/3)*(∑v,w v*sq3 (x v)):=by
      rw [mul_sum];apply sum_congr rfl;intro v _;ring
    rw [E,hb];ring
  · intro i j ij
    simp_rw [countOrbit_occ counts hc]
    rw [Fintype.sum_prod_type]
    change (∑v:I,∑k:Fin 3,w v/3*x v (i+k)*x v (j+k))=_
    have H:∀v:I,∑k:Fin 3,w v/3*x v (i+k)*x v (j+k)=w v/3*cross3 (x v):=by
      intro v;simpa using cyclic_raw_cross (x v) (w v) 0 i j ij
    simp_rw [H]
    have E:∑v,w v/3*cross3 (x v)=(1/3)*(∑v,w v*cross3 (x v)):=by
      rw [mul_sum];apply sum_congr rfl;intro v _;ring
    rw [E,hcross];ring

theorem countOrbit_raw {L:ℕ}(hL:0<L)(counts:I→Fin 3→ℕ)(hc:∀ v i,counts v i≤L)
    (v:I×Fin 3)(i:Fin 3):
    rawVec (countOrbitSeed (L:=L) counts v) i=counts v.1 (i+v.2):=by
  have E:=countOrbit_occ counts hc v i
  rw [occupancy_blockCount] at E
  unfold normalizedCount at E
  have P:(L:ℝ)≠0:=by exact_mod_cast hL.ne'
  unfold rawVec
  exact (div_left_inj' P).mp E

def countRaw (counts:I→Fin 3→ℕ)(v:I)(i:Fin 3):ℝ:=counts v i

structure RawMassCert (L:ℕ)(counts:I→Fin 3→ℕ)(w:I→ℝ)(W:ℝ):Prop where
  size : 1<L
  count_le : ∀v i, counts v i≤L
  weights_nonneg : ∀v,0≤w v
  mass_positive : 0<W
  mass_sum : ∑v,w v=W
  sums : ∑v,w v*sum3 (countRaw counts v)=W*L
  squares : ∑v,w v*sq3 (countRaw counts v)=W*((L:ℝ)^2+2*L)/3
  crosses : ∑v,w v*cross3 (countRaw counts v)=W*(L:ℝ)^2/3

theorem normalized_mass_PI {L:ℕ}{counts:I→Fin 3→ℕ}{w:I→ℝ}{W:ℝ}
    (H:RawMassCert L counts w W):
    IsPI (countOrbitLaw (L:=L) counts (fun v=>w v/W)) (fun _=>1/3):=by
  have P:(L:ℝ)≠0:=by exact_mod_cast (show L≠0 from by have T:=H.size;omega)
  have Wn:=H.mass_positive.ne'
  refine countOrbit_PI H.size counts H.count_le (fun v=>w v/W)
    (fun v=>div_nonneg (H.weights_nonneg v) (le_of_lt H.mass_positive)) ?_ ?_ ?_ ?_
  · rw [←sum_div,H.mass_sum,div_self Wn]
  · have E:∀v:I,w v/W*sum3 (normalizedCount L counts v)=
      (w v*sum3 (countRaw counts v))/(W*L):=by
      intro v;unfold sum3 normalizedCount countRaw;field_simp [P,Wn] <;> ring <;> simp
    simp_rw [E];rw [←sum_div,H.sums,div_self (mul_ne_zero Wn P)]
  · have E:∀v:I,w v/W*sq3 (normalizedCount L counts v)=
      (w v*sq3 (countRaw counts v))/(W*(L:ℝ)^2):=by
      intro v;unfold sq3 normalizedCount countRaw;field_simp [P,Wn] <;> ring <;> simp
    simp_rw [E];rw [←sum_div,H.squares];field_simp [P,Wn] <;> ring <;> simp
  · have E:∀v:I,w v/W*cross3 (normalizedCount L counts v)=
      (w v*cross3 (countRaw counts v))/(W*(L:ℝ)^2):=by
      intro v;unfold cross3 normalizedCount countRaw;field_simp [P,Wn] <;> ring <;> simp
    simp_rw [E];rw [←sum_div,H.crosses];field_simp [P,Wn] <;> ring <;> simp

theorem sortedCount_seed {L:ℕ}(hL:0 < L)(counts:I→Fin 3→ℕ)
    (hc:∀v i,counts v i ≤ L)(v:I×Fin 3):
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
theorem countOrbit_typeMass {L:ℕ}(hL:0 < L)(counts:I→Fin 3→ℕ)
    (hc:∀v i,counts v i ≤ L)(w:I→ℝ)(x:Triple):
    countTypeMass (countOrbitLaw (L:=L) counts w) x=
    ∑v,if sortTriple (counts v 0) (counts v 1) (counts v 2)=x then w v else 0:=by
  rw [countTypeMass_as_expect]
  unfold countOrbitLaw
  rw [mixture_expect]
  have C:∀v:I×Fin 3,expect (orbitLaw (countOrbitSeed (L:=L) counts v))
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

#print axioms normalized_mass_PI
#print axioms countOrbit_typeMass
end
end MathProofs.CorrelationGapBlockGridReduction.Panel
