import MathProofs.OrderValueManySure.ManySureEnvelope
import MathProofs.OrderValueFourBernoulli.EqualFourMixedLimitWitness
namespace ManySure
open OrderValue Filter Topology
open scoped BigOperators
noncomputable section

def prob (x k : ℝ) := (1-x)/(1-k)

theorem prob_bounds (x k : ℝ) (hx : x<1) (hk : k≤x) :
    0<prob x k ∧ prob x k≤1 := by
  have H : 0<1-k := by linarith
  exact ⟨div_pos (by linarith) H,(div_le_iff₀ H).2 (by linarith)⟩

theorem weight_prob (x k : ℝ) (hx : x<1) (hk : k≤x) :
    (1-k)*prob x k=1-x := by
  unfold prob
  field_simp [show 1-k≠0 by linarith]

theorem env_mixture_limit (x k t : ℝ) (hx : x<1) (hk0 : 0≤k) (hk : k≤x) :
    mixStage (1-k) (prob x k) 0 t=env x k t := by
  unfold mixStage eq4BernW env
  have E := weight_prob x k hx hk
  have hw : 0≤1-k := by linarith
  rw [max_eq_right (by ring_nf; linarith : t≤1+(1-0)*t)]
  rcases le_total t (1+(1-prob x k)*t) with h|h
  · have H := mul_le_mul_of_nonneg_left h hw
    rw [max_eq_right h,max_eq_left (by nlinarith [congrArg (fun z:ℝ=>z*t) E])]
    nlinarith [congrArg (fun z:ℝ=>z*t) E]
  · have H := mul_le_mul_of_nonneg_left h hw
    rw [max_eq_left h,max_eq_right (by nlinarith [congrArg (fun z:ℝ=>z*t) E])]
    ring

def envLaw (x k : ℝ) (hx : x<1) (hk0 : 0≤k) (hk : k≤x) (n : ℕ) : Law 3 :=
  mixLaw (1-k) (prob x k) (eq4E n) (by linarith) (by linarith)
  (prob_bounds x k hx hk).1 (prob_bounds x k hx hk).2 (eq4E_pos n) (eq4E_le n)

theorem envLaw_mean (x k : ℝ) (hx : x<1) (hk0 : 0≤k) (hk : k≤x) (n : ℕ) :
    mu (envLaw x k hx hk0 hk n)=1 := by
  unfold envLaw
  apply mixLaw_mu

theorem envLaw_stop_eq (x k t : ℝ) (hx : x<1) (hk0 : 0≤k) (hk : k≤x) (n : ℕ)
    (ht : 0≤t) :
    stop (envLaw x k hx hk0 hk n) t=mixStage (1-k) (prob x k) (eq4E n) t := by
  unfold envLaw
  exact mixLaw_stop _ _ _ _ _ _ _ _ _ _ ht

theorem envLaw_stop_limit (x k t : ℝ) (hx : x<1) (hk0 : 0≤k) (hk : k≤x)
    (ht : 0≤t) :
    Tendsto (fun n=>stop (envLaw x k hx hk0 hk n) t) atTop (𝓝 (env x k t)) := by
  have T : Tendsto eq4E atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have H : Continuous (fun e=>mixStage (1-k) (prob x k) e t) := by
    unfold mixStage eq4BernW
    fun_prop
  have HH := (H.continuousAt (x:=0)).tendsto.comp T
  rw [env_mixture_limit x k t hx hk0 hk] at HH
  simpa only [Function.comp_def,envLaw_stop_eq x k t hx hk0 hk _ ht] using HH

theorem envLaw_ratio_limit (m : ℕ) (x y ka kb : ℝ)
    (hx : x<1) (hy : y<1) (ka0 : 0≤ka) (kb0 : 0≤kb) (kax : ka≤x) (kby : kb≤y)
    (ha : raw x y≤ka) (hb : raw y x≤kb) :
    Tendsto (fun n=>
      hidden m (stop (envLaw x ka hx ka0 kax n)) (stop (envLaw y kb hy kb0 kby n))
        (stop (envLaw x ka hx ka0 kax n) 1-1) (stop (envLaw y kb hy kb0 kby n) 1-1) /
      revealed m (stop (envLaw x ka hx ka0 kax n)) (stop (envLaw y kb hy kb0 kby n))
        (stop (envLaw x ka hx ka0 kax n) 1-1) (stop (envLaw y kb hy kb0 kby n) 1-1))
      atTop (𝓝 (hidden m (env x ka) (env y kb) x y / revealed m (env x ka) (env y kb) x y)) := by
  let A (e t : ℝ) := mixStage (1-ka) (prob x ka) e t
  let B (e t : ℝ) := mixStage (1-kb) (prob y kb) e t
  let H (e : ℝ) := hidden m (A e) (B e) (A e 1-1) (B e 1-1)
  let R (e : ℝ) := revealed m (A e) (B e) (A e 1-1) (B e 1-1)
  have hcH : Continuous H := by unfold H hidden hn A B mixStage eq4BernW cutoff weight; fun_prop
  have hcR : Continuous R := by unfold R revealed rn A B mixStage eq4BernW; fun_prop
  have EA : A 0=env x ka := funext (fun t=>env_mixture_limit x ka t hx ka0 kax)
  have EB : B 0=env y kb := funext (fun t=>env_mixture_limit y kb t hy kb0 kby)
  have EAx : A 0 1-1=x := by rw [EA,env_one x ka kax]; ring
  have EBy : B 0 1-1=y := by rw [EB,env_one y kb kby]; ring
  have EH : H 0=hidden m (env x ka) (env y kb) x y := by unfold H; rw [EAx,EBy,EA,EB]
  have ER : R 0=revealed m (env x ka) (env y kb) x y := by unfold R; rw [EAx,EBy,EA,EB]
  have Rp : 0<R 0 := by
    rw [ER]; unfold revealed rn
    rw [env_last x y ka ha,env_last y x kb hb]
    have hx0 : 0≤x := ka0.trans kax
    have hy0 : 0≤y := kb0.trans kby
    positivity
  have T : Tendsto eq4E atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have TT := ((hcH.continuousAt (x:=0)).tendsto.div (hcR.continuousAt (x:=0)).tendsto Rp.ne').comp T
  rw [EH,ER] at TT
  apply TT.congr'
  filter_upwards with n
  let X := envLaw x ka hx ka0 kax n
  let Y := envLaw y kb hy kb0 kby n
  have X1 : stop X 1=A (eq4E n) 1 := envLaw_stop_eq x ka 1 hx ka0 kax n (by norm_num)
  have Y1 : stop Y 1=B (eq4E n) 1 := envLaw_stop_eq y kb 1 hy kb0 kby n (by norm_num)
  have Xn : 0≤stop X 1-1 := by linarith [stop_ge_level X 1]
  have Yn : 0≤stop Y 1-1 := by linarith [stop_ge_level Y 1]
  change H (eq4E n)/R (eq4E n)=hidden m (stop X) (stop Y) _ _/revealed m (stop X) (stop Y) _ _
  unfold H R hidden revealed hn rn
  rw [←X1,←Y1]
  have AX (t : ℝ) (ht : 0≤t) : A (eq4E n) t=stop X t := (envLaw_stop_eq x ka t hx ka0 kax n ht).symm
  have BY (t : ℝ) (ht : 0≤t) : B (eq4E n) t=stop Y t := (envLaw_stop_eq y kb t hy kb0 kby n ht).symm
  rw [AX _ (by positivity),BY _ (by positivity)]
  have ES : (∑ j∈Finset.range m,weight j*(A (eq4E n) (cutoff j (stop Y 1-1))+B (eq4E n) (cutoff j (stop X 1-1)))) =
      ∑ j∈Finset.range m,weight j*(stop X (cutoff j (stop Y 1-1))+stop Y (cutoff j (stop X 1-1))) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [AX _ (by unfold cutoff weight; positivity),BY _ (by unfold cutoff weight; positivity)]
  rw [ES]

#print axioms envLaw_ratio_limit
#print axioms env_mixture_limit
#print axioms envLaw_mean
#print axioms envLaw_stop_limit
end
end ManySure
