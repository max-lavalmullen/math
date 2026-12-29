import MathProofs.CorrelationGapBlockThreeExactDual
namespace MathProofs.CorrelationGapBlockThreeExactDual
open MathProofs.CorrelationGapBlock
open Filter Topology
noncomputable section
set_option maxHeartbeats 1500000

def periodR (h:Fin 21):Fin 3:=⟨h.val%3,Nat.mod_lt _ (by decide)⟩
def periodN (h:Fin 21)(n:ℕ):ℕ:=7*(n+1)+h.val/3
def periodSize (h:Fin 21)(n:ℕ):ℕ:=21*(n+1)+h.val
def periodOffset (h:Fin 21):ℕ:=![17,19,19,20,21,22,22,24,24,25,27,27,28,29,30,30,32,32,33,34,35] h
def periodCount (h:Fin 21)(n:ℕ):ℕ:=18*n+periodOffset h
def periodDelta (h:Fin 21):ℝ:=(periodOffset h:ℝ)-18-(6/7)*(h.val:ℝ)
def periodT (h:Fin 21)(n:ℕ):ℝ:=1/(periodSize h n:ℝ)

theorem period_size_eq (h:Fin 21)(n:ℕ):periodSize h n=secondSize (periodR h) (periodN h n):=by
  unfold periodSize secondSize periodN periodR
  simp
  omega

theorem period_count_le (h:Fin 21)(n:ℕ):periodCount h n≤periodSize h n:=by
  fin_cases h <;> simp [periodCount,periodSize,periodOffset] <;> omega

theorem period_t_positive (h:Fin 21)(n:ℕ):0<periodT h n:=by
  unfold periodT periodSize
  positivity

theorem periodT_tendsto (h:Fin 21):Tendsto (periodT h) atTop (𝓝 0):=by
  have H:Tendsto (periodSize h) atTop atTop:=by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop b] with n hn
    unfold periodSize
    omega
  have I:Tendsto (fun n:ℕ=>1/(n:ℝ)) atTop (𝓝 0):=by
    simp_rw [one_div]
    exact tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  exact I.comp H

theorem periodA_eq (h:Fin 21)(n:ℕ):
    (periodCount h n:ℝ)/(periodSize h n:ℝ)=a (periodT h n) (periodDelta h):=by
  have P:0<(periodSize h n:ℝ):=by unfold periodSize;positivity
  unfold periodCount periodDelta periodT a
  push_cast
  field_simp [P.ne']
  unfold periodSize
  push_cast
  ring

theorem periodDelta_near (h:Fin 21):
    |(49/162)*periodDelta h-(3/2)*residueSlope (periodR h).val|<49/324:=by
  fin_cases h <;>
    simp [periodDelta,periodOffset,periodR,residueSlope] <;>
    apply abs_lt.mpr <;> constructor <;> norm_num

theorem periodA_tendsto (h:Fin 21):
    Tendsto (fun n=>a (periodT h n) (periodDelta h)) atTop (𝓝 (6/7)):=by
  unfold a
  simpa using (tendsto_const_nhds.add ((periodT_tendsto h).const_mul (periodDelta h)) :
    Tendsto (fun n=>6/7+periodDelta h*periodT h n) atTop (𝓝 (6/7+periodDelta h*0)))

#print axioms period_count_le
#print axioms periodA_eq
#print axioms periodDelta_near
#print axioms periodA_tendsto
end
end MathProofs.CorrelationGapBlockThreeExactDual
