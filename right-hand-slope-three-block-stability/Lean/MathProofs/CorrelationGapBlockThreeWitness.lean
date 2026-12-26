import MathProofs.CorrelationGapBlockMixture
import MathProofs.CorrelationGapBlockThreeWeights
namespace MathProofs.CorrelationGapBlock
open Finset hiding expect
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockThreeSharp
noncomputable section
set_option maxHeartbeats 1500000

def threeWeights (L:ℝ):Fin 6→ℝ:=![w L/3,w L/3,w L/3,b L,c L,d L]
def threeCounts (n:ℕ)(r:Fin 6):Fin 3→ℕ:=
  ![![18*n,0,0],![0,18*n,0],![0,0,18*n],
    ![21*n,21*n,21*n],![7*n-1,7*n-1,7*n-1],![7*n,7*n,7*n]] r
def threeOcc (L:ℝ)(r:Fin 6):Fin 3→ℝ:=
  ![![6/7,0,0],![0,6/7,0],![0,0,6/7],
    ![1,1,1],![low L,low L,low L],![1/3,1/3,1/3]] r

def threeSeed (n:ℕ)(r:Fin 6):Bundle (Ground 3 (21*n)):=countSeed (threeCounts n r)

theorem threeSeed_occupancy (n:ℕ)(hn:0<n)(r:Fin 6)(i:Fin 3):
    occupancy (threeSeed n r) i=threeOcc (21*n:ℕ) r i:=by
  have P:0<(n:ℝ):=by exact_mod_cast hn
  have C:1≤7*n:=by omega
  unfold threeSeed
  rw [occupancy_countSeed _ _ (by fin_cases r <;> fin_cases i <;> simp [threeCounts] <;> omega)]
  fin_cases r <;> fin_cases i <;> simp [threeCounts,threeOcc,low,Nat.cast_sub C] <;>
    push_cast <;> field_simp [P.ne'] <;> ring

theorem threeWeights_nonneg (L:ℝ)(h:21≤L)(r:Fin 6):0≤threeWeights L r:=by
  obtain ⟨W,B,C,D⟩:=weights_nonneg L h
  fin_cases r <;> simp [threeWeights] <;> positivity

theorem threeWeights_mass (L:ℝ)(h:21≤L):∑r,threeWeights L r=1:=by
  simp [Fin.sum_univ_succ,threeWeights]
  linarith only [weight_mass L h]

theorem threeOcc_first (L:ℝ)(h:21≤L)(i:Fin 3):
    ∑r,threeWeights L r*threeOcc L r i=1/3:=by
  fin_cases i <;> simp [Fin.sum_univ_succ,threeWeights,threeOcc] <;> linarith only [weight_first L h]

theorem threeOcc_second (L:ℝ)(h:21≤L)(i:Fin 3):
    ∑r,threeWeights L r*(threeOcc L r i)^2=1/9+2/(9*L):=by
  fin_cases i <;> simp [Fin.sum_univ_succ,threeWeights,threeOcc] <;> linarith only [weight_second L h]

theorem threeOcc_cross (L:ℝ)(h:21≤L)(i j:Fin 3)(ij:i≠j):
    ∑r,threeWeights L r*threeOcc L r i*threeOcc L r j=1/9:=by
  fin_cases i <;> fin_cases j
  all_goals first | contradiction | (simp [Fin.sum_univ_succ,threeWeights,threeOcc]; nlinarith only [weight_cross L h])

theorem threeOcc_coverage (L:ℝ)(h:21≤L):
    ∑r,threeWeights L r*(1-∏i:Fin 3,(1-threeOcc L r i))=
      19/27+49/(486*L)-7/(162*L^2):=by
  simp [Fin.sum_univ_succ,Fin.prod_univ_three,threeWeights,threeOcc]
  nlinarith only [weight_coverage L h]

def threeWitness (n:ℕ):Law (Ground 3 (21*n)):=
  orbitMixture (threeWeights (21*n:ℕ)) (threeSeed n)

theorem threeWitness_PI (n:ℕ)(hn:0<n):
    IsPI (threeWitness n) (fun _=>1/3):=by
  have L:21≤((21*n:ℕ):ℝ):=by exact_mod_cast (show 21≤21*n by omega)
  unfold threeWitness
  apply mixture_PI (by omega) _ _ _ (threeWeights_nonneg _ L) (threeWeights_mass _ L)
  · intro i
    simp_rw [threeSeed_occupancy n hn]
    exact threeOcc_first _ L i
  · intro i
    simp_rw [threeSeed_occupancy n hn]
    rw [threeOcc_second _ L i]
    ring
  · intro i j ij
    simp_rw [threeSeed_occupancy n hn]
    rw [threeOcc_cross _ L i j ij]
    norm_num

theorem threeWitness_coverage (n:ℕ)(hn:0<n):
    expect (threeWitness n) coverage=
      19/27+49/(486*((21*n:ℕ):ℝ))-7/(162*((21*n:ℕ):ℝ)^2):=by
  have L:21≤((21*n:ℕ):ℝ):=by exact_mod_cast (show 21≤21*n by omega)
  unfold threeWitness
  rw [mixture_coverage]
  unfold coverage
  simp_rw [threeSeed_occupancy n hn]
  exact threeOcc_coverage _ L

#print axioms threeWitness_PI
#print axioms threeWitness_coverage
end
end MathProofs.CorrelationGapBlock
