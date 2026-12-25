import MathProofs.OrderValueActiveSecondOrder.FourthOrderPopulationBinary
namespace OrderValue
namespace HeterogeneousSure
open Finset Filter Topology
noncomputable section
set_option maxHeartbeats 1500000

/-- Uniform per-label perturbations control the finite average. -/
theorem population_average_perturbation {ι:Type*}(A:Finset ι)(z w:ι→ℝ)(e:ℝ)
    (ne:A.Nonempty)(h:∀ i∈A,|z i-w i|≤e):
    |average z A-average w A|≤e:=by
  classical
  have cp:0<(A.card:ℝ):=by exact_mod_cast card_pos.mpr ne
  have D:average z A-average w A=(∑ i∈A,(z i-w i))/(A.card:ℝ):=by
    unfold average
    rw [sum_sub_distrib,sub_div]
  rw [D,abs_div,abs_of_pos cp]
  apply (div_le_iff₀ cp).mpr
  calc
    _≤∑ i∈A,|z i-w i|:=abs_sum_le_sum_abs _ _
    _≤∑ i∈A,e:=sum_le_sum h
    _=e*(A.card:ℝ):=by rw [sum_const,nsmul_eq_mul,mul_comm]

/-- Binary mesoscopic populations are robust under uniform perturbations
that are small relative to u, even at discontinuous fixed level sets. -/
theorem population_transport (N:ℕ→ℕ)(A:∀ n,Finset (Fin (N n)))
    (z w:∀ n,Fin (N n)→ℝ)(u e:ℕ→ℝ)(α:ℝ)(ap:0<α)
    (U:Tendsto u atTop (𝓝 0))
    (valid:∀ᶠ n in atTop,(A n).Nonempty ∧ 0<u n ∧ 0≤e n ∧
      (∀ i∈A n,0≤w n i ∧ w n i≤1) ∧ (∀ i∈A n,|z n i-w n i|≤e n))
    (err:Tendsto (fun n=>e n/u n) atTop (𝓝 0))
    (Mean:Tendsto (fun n=>average (z n) (A n)/u n) atTop (𝓝 α))
    (Levels:∀ θ:ℝ,0<θ → θ<1 →
      Tendsto (fun n=>((A n).filter (fun i=>θ<z n i)).card/(((A n).card:ℝ)*u n)) atTop (𝓝 α)):
    Tendsto (fun n=>average (w n) (A n)/u n) atTop (𝓝 α) ∧
    (∀ θ:ℝ,0<θ → θ<1 →
      Tendsto (fun n=>((A n).filter (fun i=>θ<w n i)).card/(((A n).card:ℝ)*u n)) atTop (𝓝 α)) ∧
    (∀ θ:ℝ,0<θ → θ<1 →
      Tendsto (fun n=>average (fun i=>|w n i-(if θ<w n i then 1 else 0)|) (A n)/u n) atTop (𝓝 0)):=by
  have E:Tendsto e atTop (𝓝 0):=by
    apply (show Tendsto (fun n=>e n/u n*u n) atTop (𝓝 0) by simpa using err.mul U).congr'
    filter_upwards [valid] with n H
    field_simp [H.2.1.ne']
  have D:Tendsto (fun n=>average (w n) (A n)/u n-average (z n) (A n)/u n) atTop (𝓝 0):=by
    apply Metric.tendsto_nhds.2
    intro ε ep
    filter_upwards [valid,err.eventually_lt_const ep] with n H J
    have I:=population_average_perturbation (A n) (z n) (w n) (e n) H.1 H.2.2.2.2
    rw [Real.dist_eq,sub_zero,←sub_div,abs_div,abs_of_pos H.2.1,abs_sub_comm]
    exact (div_le_div_of_nonneg_right I H.2.1.le).trans_lt J
  have MeanW:Tendsto (fun n=>average (w n) (A n)/u n) atTop (𝓝 α):=by
    apply (show Tendsto _ atTop (𝓝 α) by simpa using D.add Mean).congr
    intro n;ring
  have LevelW:∀ θ:ℝ,0<θ → θ<1 →
      Tendsto (fun n=>((A n).filter (fun i=>θ<w n i)).card/(((A n).card:ℝ)*u n)) atTop (𝓝 α):=by
    intro θ θp θ1
    let δ:=min θ (1-θ)/2
    have dp:0<δ:=div_pos (lt_min θp (by linarith)) (by norm_num)
    have dl:δ<θ:=by dsimp [δ];linarith only [min_le_left θ (1-θ),θp]
    have dh:δ<1-θ:=by dsimp [δ];linarith only [min_le_right θ (1-θ),θ1]
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (Levels (θ+δ) (by linarith) (by linarith)) (Levels (θ-δ) (by linarith) (by linarith))
    · filter_upwards [valid,E.eventually_lt_const dp] with n H J
      apply div_le_div_of_nonneg_right _ (mul_nonneg (Nat.cast_nonneg _) H.2.1.le)
      exact_mod_cast (show ((A n).filter (fun i=>θ+δ<z n i)).card≤((A n).filter (fun i=>θ<w n i)).card by
        apply card_le_card
        intro i hi
        obtain ⟨hA,hz⟩:=mem_filter.mp hi
        have K:=abs_le.mp (H.2.2.2.2 i hA)
        exact mem_filter.mpr ⟨hA,by linarith⟩)
    · filter_upwards [valid,E.eventually_lt_const dp] with n H J
      apply div_le_div_of_nonneg_right _ (mul_nonneg (Nat.cast_nonneg _) H.2.1.le)
      exact_mod_cast (show ((A n).filter (fun i=>θ<w n i)).card≤((A n).filter (fun i=>θ-δ<z n i)).card by
        apply card_le_card
        intro i hi
        obtain ⟨hA,hw⟩:=mem_filter.mp hi
        have K:=abs_le.mp (H.2.2.2.2 i hA)
        exact mem_filter.mpr ⟨hA,by linarith⟩)
  refine ⟨MeanW,LevelW,?_⟩
  intro θ θp θ1
  apply (population_binary_family N A w (fun _=>1) u α θ ap θp θ1 ?_ ?_ ?_).congr
  · intro n
    simp
  · filter_upwards [valid] with n H
    exact ⟨H.1,by norm_num,H.2.1,H.2.2.2.1⟩
  · simpa using MeanW
  · intro η hp h1
    simpa using LevelW η hp h1

#print axioms population_average_perturbation
#print axioms population_transport
end
end HeterogeneousSure
end OrderValue
