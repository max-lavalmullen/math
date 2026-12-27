import MathProofs.CorrelationGapBlockThreeSecondContinuity
import MathProofs.CorrelationGapBlockMixture
import MathProofs.CorrelationGapBlockThreeUpper
namespace MathProofs.CorrelationGapBlock
open Finset hiding expect
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockThreeSecondWeights
open Filter Topology
noncomputable section
set_option maxHeartbeats 1500000

def secondSize (r:Fin 3)(n:ℕ):ℕ:=3*n+r.val
def roundedCount (L:ℕ):ℕ:=(6*L+3)/7
def secondT (r:Fin 3)(n:ℕ):ℝ:=1/(secondSize r n:ℝ)
def secondA (r:Fin 3)(n:ℕ):ℝ:=(roundedCount (secondSize r n):ℝ)/(secondSize r n:ℝ)

def eLow (r:Fin 3):ℝ:=![1,0,1] r
def eHigh (r:Fin 3):ℝ:=![0,1,1] r
def lowCounts (r:Fin 3)(n:ℕ):Fin 3→ℕ:=
  ![![n-1,n,n],![n,n,n],![n+1,n,n]] r
def highCounts (r:Fin 3)(n:ℕ):Fin 3→ℕ:=
  ![![n,n,n],![n+1,n,n],![n+1,n+1,n]] r
def secondCounts (r:Fin 3)(n:ℕ):Fin 4→Fin 3→ℕ:=
  ![![roundedCount (secondSize r n),0,0],
    ![secondSize r n,secondSize r n,secondSize r n],
    lowCounts r n,highCounts r n]

def lowOffset (r:Fin 3):Fin 3→ℝ:=
  ![![-1,0,0],![-1/3,-1/3,-1/3],![1/3,-2/3,-2/3]] r
def highOffset (r:Fin 3):Fin 3→ℝ:=
  ![![0,0,0],![2/3,-1/3,-1/3],![1/3,1/3,-2/3]] r
def secondCenter (r:Fin 3)(t a:ℝ):Fin 4→Fin 3→ℝ:=
  ![![a-1/3,-1/3,-1/3],![2/3,2/3,2/3],
    (fun i=>t*lowOffset r i),(fun i=>t*highOffset r i)]

def secondMass (r:Fin 3)(t a:ℝ):Fin 4→ℝ:=
  ![t*alpha t a (eLow r) (eHigh r),t*beta t a (eLow r) (eHigh r),
    central t a (eLow r) (eHigh r),centralHigh t a (eLow r) (eHigh r)]

def secondSeed (r:Fin 3)(n:ℕ)(v:Fin 4×Fin 3):Bundle (Ground 3 (secondSize r n)):=
  countSeed (fun i=>secondCounts r n v.1 (i+v.2))
def secondWeight (r:Fin 3)(n:ℕ)(v:Fin 4×Fin 3):ℝ:=
  secondMass r (secondT r n) (secondA r n) v.1/3

def secondWitness (r:Fin 3)(n:ℕ):Law (Ground 3 (secondSize r n)):=
  orbitMixture (secondWeight r n) (secondSeed r n)

theorem secondSize_pos (r:Fin 3)(n:ℕ)(hn:0<n):0<secondSize r n:=by
  unfold secondSize;omega

theorem roundedCount_le (L:ℕ)(h:0<L):roundedCount L≤L:=by
  unfold roundedCount
  omega

theorem second_t_pos (r:Fin 3)(n:ℕ)(hn:0<n):0<secondT r n:=by
  unfold secondT
  have P:0<(secondSize r n:ℝ):=by exact_mod_cast secondSize_pos r n hn
  positivity

theorem second_rounding (r:Fin 3)(n:ℕ)(hn:0<n):
    |secondA r n-6/7|≤secondT r n:=by
  let L:=secondSize r n
  let k:=roundedCount L
  have Lp:0<(L:ℝ):=by exact_mod_cast secondSize_pos r n hn
  have A:7*k≤6*L+3:=by dsimp [k,roundedCount];omega
  have B:6*L+3<7*(k+1):=by dsimp [k,roundedCount];omega
  have A':7*(k:ℝ)≤6*(L:ℝ)+3:=by exact_mod_cast A
  have B':6*(L:ℝ)+3<7*((k:ℝ)+1):=by exact_mod_cast B
  change |(k:ℝ)/(L:ℝ)-6/7|≤1/(L:ℝ)
  rw [show (k:ℝ)/(L:ℝ)-6/7=((k:ℝ)-6*(L:ℝ)/7)/(L:ℝ) by field_simp [Lp.ne'];ring]
  rw [abs_div,abs_of_pos Lp]
  apply (div_le_div_iff_of_pos_right Lp).2
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem secondSize_tendsto (r:Fin 3):Tendsto (secondSize r) atTop atTop:=by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop b] with n hn
  unfold secondSize
  omega

theorem secondT_tendsto (r:Fin 3):Tendsto (secondT r) atTop (𝓝 0):=by
  have I:Tendsto (fun n:ℕ=>1/(n:ℝ)) atTop (𝓝 0):=by
    simp_rw [one_div]
    exact tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  exact I.comp (secondSize_tendsto r)

theorem secondA_tendsto (r:Fin 3):Tendsto (secondA r) atTop (𝓝 (6/7)):=by
  have T:=secondT_tendsto r
  have A:Tendsto (fun n=>6/7-secondT r n) atTop (𝓝 (6/7)):=by
    simpa using (tendsto_const_nhds.sub T : Tendsto (fun n=>6/7-secondT r n) atTop (𝓝 (6/7-0)))
  have B:Tendsto (fun n=>6/7+secondT r n) atTop (𝓝 (6/7)):=by
    simpa using (tendsto_const_nhds.add T : Tendsto (fun n=>6/7+secondT r n) atTop (𝓝 (6/7+0)))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' A B
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have H:=abs_le.mp (second_rounding r n hn)
    linarith only [H.1]
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have H:=abs_le.mp (second_rounding r n hn)
    linarith only [H.2]

theorem secondCounts_le (r:Fin 3)(n:ℕ)(hn:0<n)(v:Fin 4)(i:Fin 3):
    secondCounts r n v i≤secondSize r n:=by
  have K:=roundedCount_le _ (secondSize_pos r n hn)
  fin_cases v <;> fin_cases i <;> fin_cases r <;>
    simp [secondCounts,lowCounts,highCounts,secondSize] at K ⊢ <;> omega

theorem secondCount_centered (r:Fin 3)(n:ℕ)(hn:0<n)(v:Fin 4)(i:Fin 3):
    (secondCounts r n v i:ℝ)/(secondSize r n:ℝ)-1/3=
      secondCenter r (secondT r n) (secondA r n) v i:=by
  have Hp:0<(secondSize r n:ℝ):=by exact_mod_cast secondSize_pos r n hn
  have C:1≤n:=hn
  fin_cases v <;> fin_cases i <;> fin_cases r <;>
    simp [secondCounts,lowCounts,highCounts,lowOffset,highOffset,secondCenter,secondT,secondA,Nat.cast_sub C] <;>
    push_cast <;> simp [secondSize] at Hp ⊢ <;> field_simp [Hp.ne'] <;> ring

theorem secondSeed_occupancy (r:Fin 3)(n:ℕ)(hn:0<n)(v:Fin 4×Fin 3)(i:Fin 3):
    occupancy (secondSeed r n v) i=
      secondCenter r (secondT r n) (secondA r n) v.1 (i+v.2)+1/3:=by
  unfold secondSeed
  rw [occupancy_countSeed (fun j=>secondCounts r n v.1 (j+v.2)) i (secondCounts_le r n hn v.1 (i+v.2))]
  linarith only [secondCount_centered r n hn v.1 (i+v.2)]

theorem secondMass_nonneg_eventual (r:Fin 3):
    ∀ᶠ n in atTop,(∀v:Fin 4,0≤secondMass r (secondT r n) (secondA r n) v) ∧
      det (secondT r n) (secondA r n) (eLow r) (eHigh r)≠0:=by
  have P:=eventual_positive_weights (secondT r) (secondA r) (secondT_tendsto r) (secondA_tendsto r) (eLow r) (eHigh r)
  filter_upwards [P,eventually_gt_atTop (0:ℕ)] with n h hn
  obtain ⟨A,B,C,D,E⟩:=h
  have T:=second_t_pos r n hn
  refine ⟨?_,E⟩
  intro v
  fin_cases v <;> simp [secondMass] <;> positivity

#print axioms secondSeed_occupancy
#print axioms secondA_tendsto
#print axioms secondMass_nonneg_eventual
end
end MathProofs.CorrelationGapBlock
