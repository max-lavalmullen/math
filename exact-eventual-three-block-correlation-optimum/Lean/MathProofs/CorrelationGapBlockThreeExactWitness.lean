import MathProofs.CorrelationGapBlockThreeExactPeriod
namespace MathProofs.CorrelationGapBlockThreeExactDual
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockThreeSecondWeights
open Finset hiding expect
open Filter Topology
noncomputable section
set_option maxHeartbeats 1500000

def exactCounts (h:Fin 21)(n:ℕ):Fin 4→Fin 3→ℕ:=
    ![![periodCount h n,0,0],![periodSize h n,periodSize h n,periodSize h n],
      lowCounts (periodR h) (periodN h n),highCounts (periodR h) (periodN h n)]
def exactSeed (h:Fin 21)(n:ℕ)(v:Fin 4×Fin 3):Bundle (Ground 3 (periodSize h n)):=
    countSeed (fun i=>exactCounts h n v.1 (i+v.2))
def exactWeight (h:Fin 21)(n:ℕ)(v:Fin 4×Fin 3):ℝ:=
    secondMass (periodR h) (periodT h n) (a (periodT h n) (periodDelta h)) v.1/3
def exactWitness (h:Fin 21)(n:ℕ):Law (Ground 3 (periodSize h n)):=
    orbitMixture (exactWeight h n) (exactSeed h n)

theorem exactCounts_le (h:Fin 21)(n:ℕ)(v:Fin 4)(i:Fin 3):exactCounts h n v i≤periodSize h n:=by
  have P:=period_count_le h n
  have N:0<periodN h n:=by unfold periodN;omega
  have S:=period_size_eq h n
  fin_cases v
  · fin_cases i <;> simp [exactCounts,P]
  · fin_cases i <;> simp [exactCounts]
  · simpa [exactCounts,secondCounts,S] using secondCounts_le (periodR h) (periodN h n) N (2:Fin 4) i
  · simpa [exactCounts,secondCounts,S] using secondCounts_le (periodR h) (periodN h n) N (3:Fin 4) i

theorem exactCount_centered (h:Fin 21)(n:ℕ)(v:Fin 4)(i:Fin 3):
    (exactCounts h n v i:ℝ)/(periodSize h n:ℝ)-1/3=
      secondCenter (periodR h) (periodT h n) (a (periodT h n) (periodDelta h)) v i:=by
  have N:0<periodN h n:=by unfold periodN;omega
  have S:=period_size_eq h n
  have Sp:0<(periodSize h n:ℝ):=by unfold periodSize;positivity
  fin_cases v
  · fin_cases i <;> simp [exactCounts,secondCenter,periodA_eq] <;> ring
  · fin_cases i <;> simp [exactCounts,secondCenter,Sp.ne'] <;> ring
  · have H:=secondCount_centered (periodR h) (periodN h n) N (2:Fin 4) i
    rw [←S] at H
    simpa [secondCounts,secondCenter,exactCounts,secondT,periodT,S] using H
  · have H:=secondCount_centered (periodR h) (periodN h n) N (3:Fin 4) i
    rw [←S] at H
    simpa [secondCounts,secondCenter,exactCounts,secondT,periodT,S] using H

theorem exactSeed_occupancy (h:Fin 21)(n:ℕ)(v:Fin 4×Fin 3)(i:Fin 3):
    occupancy (exactSeed h n v) i=
      secondCenter (periodR h) (periodT h n) (a (periodT h n) (periodDelta h)) v.1 (i+v.2)+1/3:=by
  unfold exactSeed
  rw [occupancy_countSeed (fun j=>exactCounts h n v.1 (j+v.2)) i (exactCounts_le h n v.1 (i+v.2))]
  linarith only [exactCount_centered h n v.1 (i+v.2)]

theorem exactWeight_sum (h:Fin 21)(n:ℕ):∑v,exactWeight h n v=1:=by
  unfold exactWeight
  rw [Fintype.sum_prod_type]
  simp [Fin.sum_univ_succ]
  have H:=secondMass_sum (periodR h) (periodT h n) (a (periodT h n) (periodDelta h))
  simp [Fin.sum_univ_succ] at H
  linarith only [H]

theorem exactWitness_PI_eventual (h:Fin 21):
    ∀ᶠ n in atTop,IsPI (exactWitness h n) (fun _=>1/3):=by
  let r:=periodR h
  have T:=periodT_tendsto h
  have A0:=periodA_tendsto h
  have pos:=eventual_positive_weights (periodT h) (fun n=>a (periodT h n) (periodDelta h)) T A0 (eLow r) (eHigh r)
  filter_upwards [pos] with n H
  obtain ⟨PA,PB,PC,PD,D⟩:=H
  let t:=periodT h n
  let z:=a t (periodDelta h)
  let w:=secondMass r t z
  let x:=secondCenter r t z
  have Tp:0<t:=period_t_positive h n
  have M:∑v,w v=1:=secondMass_sum r t z
  have A:∑v,w v*sum3 (x v)=0:=second_center_mean r t z
  obtain ⟨B,C⟩:=second_center_squares_cross r t z D
  change (∑v,w v*sq3 (x v))=2*t/3 at B
  change (∑v,w v*cross3 (x v))=0 at C
  have hn':1<periodSize h n:=by unfold periodSize;omega
  have N:∀v:Fin 4×Fin 3,0≤exactWeight h n v:=by
    rintro ⟨v,j⟩
    unfold exactWeight
    apply div_nonneg _ (by norm_num)
    change 0≤w v
    unfold w secondMass
    fin_cases v <;> simp <;> positivity
  unfold exactWitness
  refine mixture_PI hn' (exactWeight h n) (exactSeed h n) (1/3) N (exactWeight_sum h n) ?_ ?_ ?_
  · intro i
    simp_rw [exactSeed_occupancy h n]
    rw [Fintype.sum_prod_type]
    change (∑v:Fin 4,∑j:Fin 3,(w v/3)*(x v (i+j)+1/3))=1/3
    simp_rw [cyclic_raw_first,sum_add_distrib]
    have E:∑v,w v/3*sum3 (x v)=(1/3)*(∑v,w v*sum3 (x v)):=by
      rw [mul_sum];apply sum_congr rfl;intro v _;ring
    rw [E,←sum_mul,A,M]
    ring
  · intro i
    simp_rw [exactSeed_occupancy h n]
    rw [Fintype.sum_prod_type]
    change (∑v:Fin 4,∑j:Fin 3,(w v/3)*(x v (i+j)+1/3)^2)=_
    simp_rw [cyclic_raw_second,sum_add_distrib]
    have E:∑v,w v/3*sq3 (x v)=(1/3)*(∑v,w v*sq3 (x v)):=by
      rw [mul_sum];apply sum_congr rfl;intro v _;ring
    have F:∑v,2*w v*(1/3)/3*sum3 (x v)=(2/9)*(∑v,w v*sum3 (x v)):=by
      rw [mul_sum];apply sum_congr rfl;intro v _;ring
    rw [E,F,←sum_mul,B,A,M]
    unfold t periodT
    ring
  · intro i j ij
    simp_rw [exactSeed_occupancy h n]
    rw [Fintype.sum_prod_type]
    change (∑v:Fin 4,∑k:Fin 3,(w v/3)*(x v (i+k)+1/3)*(x v (j+k)+1/3))=_
    simp_rw [cyclic_raw_cross _ _ _ i j ij,sum_add_distrib]
    have E:∑v,w v/3*cross3 (x v)=(1/3)*(∑v,w v*cross3 (x v)):=by
      rw [mul_sum];apply sum_congr rfl;intro v _;ring
    have F:∑v,2*w v*(1/3)/3*sum3 (x v)=(2/9)*(∑v,w v*sum3 (x v)):=by
      rw [mul_sum];apply sum_congr rfl;intro v _;ring
    rw [E,F,←sum_mul,C,A,M]
    ring

#print axioms exactSeed_occupancy
#print axioms exactWitness_PI_eventual
end
end MathProofs.CorrelationGapBlockThreeExactDual
