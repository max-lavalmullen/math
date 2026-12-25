import MathProofs.OrderValueActiveSecondOrder.FourthOrderPopulationFromProfile
namespace OrderValue
namespace HeterogeneousSure
open Finset Filter Topology
noncomputable section
set_option maxHeartbeats 1500000

/-- A finite binary approximation estimate for normalized weights.
A second threshold arbitrarily close to one controls the mass error. -/
theorem population_binary_error {ι:Type*}[DecidableEq ι](A:Finset ι)(z:ι→ℝ)
    (θ η:ℝ)(θη:θ<η)(η1:η≤1)(zB:∀ i∈A,0≤z i ∧ z i≤1):
    (∑ i∈A,|z i-(if θ<z i then 1 else 0)|)≤
      (∑ i∈A,z i)+(A.filter (fun i=>θ<z i)).card-
        2*η*(A.filter (fun i=>η<z i)).card:=by
  classical
  have E:∀ i∈A,|z i-(if θ<z i then 1 else 0)|≤
      z i+(if θ<z i then 1 else 0)-2*η*(if η<z i then 1 else 0):=by
    intro i hi
    have H:=zB i hi
    by_cases h:η<z i
    · have hθ:θ<z i:=θη.trans h
      rw [if_pos hθ,if_pos h,abs_of_nonpos (by linarith)]
      linarith
    · rw [if_neg h]
      by_cases hθ:θ<z i
      · rw [if_pos hθ,abs_of_nonpos (by linarith)]
        linarith only [H.1]
      · rw [if_neg hθ,sub_zero,abs_of_nonneg H.1]
        ring_nf
        exact le_rfl
  calc
    _≤∑ i∈A,(z i+(if θ<z i then 1 else 0)-2*η*(if η<z i then 1 else 0)):=sum_le_sum E
    _=_:=by
      rw [sum_sub_distrib,sum_add_distrib,←mul_sum,←sum_filter,←sum_filter]
      simp

/-- If every fixed interior upper level has mesoscopic mass alpha and
the normalized first moment has the same limit, replacing each point by
its binary threshold indicator loses o(u) mean absolute mass. -/
theorem population_binary_family (N:ℕ→ℕ)(A:∀ n,Finset (Fin (N n)))
    (s:∀ n,Fin (N n)→ℝ)(M u:ℕ→ℝ)(α θ:ℝ)(ap:0<α)(tp:0<θ)(t1:θ<1)
    (valid:∀ᶠ n in atTop,(A n).Nonempty ∧ 0<M n ∧ 0<u n ∧
      (∀ i∈A n,0≤s n i ∧ s n i≤M n))
    (Mean:Tendsto (fun n=>average (s n) (A n)/(M n*u n)) atTop (𝓝 α))
    (Levels:∀ η:ℝ,0<η → η<1 →
      Tendsto (fun n=>((A n).filter (fun i=>η*M n<s n i)).card/(((A n).card:ℝ)*u n)) atTop (𝓝 α)):
    Tendsto (fun n=>average (fun i=>|s n i/M n-(if θ*M n<s n i then 1 else 0)|) (A n)/u n) atTop (𝓝 0):=by
  apply Metric.tendsto_nhds.2
  intro ε ep
  let δ:=min ((1-θ)/2) (ε/(4*α))
  have dp:0<δ:=lt_min (by linarith) (by positivity)
  have Dθ:δ≤(1-θ)/2:=min_le_left _ _
  have Dε:δ≤ε/(4*α):=min_le_right _ _
  let η:=1-δ
  have ηθ:θ<η:=by dsimp [η];linarith
  have ηp:0<η:=tp.trans ηθ
  have η1:η<1:=by dsimp [η];linarith
  have limit:α+α-2*η*α<ε:=by
    have D:= (le_div_iff₀ (show 0<4*α by positivity)).mp Dε
    dsimp [η]
    nlinarith only [D,ep]
  have C:=((Mean.add (Levels θ tp t1)).sub ((tendsto_const_nhds (x:=2*η)).mul (Levels η ηp η1)))
  filter_upwards [valid,C.eventually_lt_const limit] with n H L
  obtain ⟨ne,Mp,up,SB⟩:=H
  let z i:=s n i/M n
  have zB:∀ i∈A n,0≤z i ∧ z i≤1:=fun i hi=>⟨div_nonneg (SB i hi).1 Mp.le,(div_le_one Mp).mpr (SB i hi).2⟩
  have E:=population_binary_error (A n) z θ η ηθ η1.le zB
  have setθ:(A n).filter (fun i=>θ<z i)=(A n).filter (fun i=>θ*M n<s n i):=by
    ext i
    simp only [mem_filter,z,lt_div_iff₀ Mp]
  have setη:(A n).filter (fun i=>η<z i)=(A n).filter (fun i=>η*M n<s n i):=by
    ext i
    simp only [mem_filter,z,lt_div_iff₀ Mp]
  rw [setθ,setη] at E
  let c:ℝ:=(A n).card
  have cp:0<c:=by dsimp [c];exact_mod_cast card_pos.mpr ne
  have E':(∑ i∈A n,|s n i/M n-(if θ*M n<s n i then 1 else 0)|)≤
      (∑ i∈A n,s n i)/M n+((A n).filter (fun i=>θ*M n<s n i)).card-
        2*η*((A n).filter (fun i=>η*M n<s n i)).card:=by
    have H1:(∑ i∈A n,z i)=(∑ i∈A n,s n i)/M n:=by rw [sum_div]
    rw [H1] at E
    simpa [z,lt_div_iff₀ Mp] using E
  have bound:average (fun i=>|s n i/M n-(if θ*M n<s n i then 1 else 0)|) (A n)/u n≤
    average (s n) (A n)/(M n*u n)+((A n).filter (fun i=>θ*M n<s n i)).card/(c*u n)-
      2*η*(((A n).filter (fun i=>η*M n<s n i)).card/(c*u n)):=by
    have S:=div_le_div_of_nonneg_right E' (mul_nonneg cp.le up.le)
    unfold average
    change (∑ i∈A n,|s n i/M n-(if θ*M n<s n i then 1 else 0)|)/c/u n≤_
    rw [div_div]
    exact S.trans_eq (by field_simp [cp.ne',Mp.ne',up.ne'] <;> ring)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg]
  · exact bound.trans_lt L
  · exact div_nonneg (average_nonneg _ _ (fun i _=>abs_nonneg _)) up.le

#print axioms population_binary_error
#print axioms population_binary_family
end
end HeterogeneousSure
end OrderValue
