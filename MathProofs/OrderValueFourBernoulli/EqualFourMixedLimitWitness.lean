import MathProofs.OrderValueFourBernoulli.EqualFourMixedLimitPayoffs
namespace OrderValue
open scoped BigOperators
open Filter Topology
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
private theorem mixFin3two_ne_zero : (2:Fin 3)≠0 := by decide
private theorem mixFin3two_ne_one : (2:Fin 3)≠1 := by decide

theorem mix_sqrt_bounds :
 (2449489742:ℝ)/1000000000≤Real.sqrt 6 ∧ Real.sqrt 6≤(2449489743:ℝ)/1000000000 := by
 let r:=Real.sqrt (6:ℝ)
 have hr : r^2=6 := Real.sq_sqrt (by norm_num)
 have r0 : 0≤r := Real.sqrt_nonneg _
 constructor
 · by_contra! h
   nlinarith only [hr,r0,h,mul_nonneg r0 (show 0≤(2449489742:ℝ)/1000000000-r by linarith)]
 · by_contra! h
   nlinarith only [hr,r0,h,mul_nonneg r0 (show 0≤r-(2449489743:ℝ)/1000000000 by linarith)]

theorem mixB_bounds : 0<mixB (Real.sqrt 6) ∧ mixB (Real.sqrt 6)≤1 := by
 unfold mixB
 constructor <;> linarith only [mix_sqrt_bounds.1,mix_sqrt_bounds.2]
theorem mixP_bounds : 0<mixP (Real.sqrt 6) ∧ mixP (Real.sqrt 6)≤1 := by
 unfold mixP
 constructor <;> linarith only [mix_sqrt_bounds.1,mix_sqrt_bounds.2]
theorem mixW_bounds : 0≤mixW (Real.sqrt 6) ∧ mixW (Real.sqrt 6)≤1 := by
 unfold mixW
 constructor <;> linarith only [mix_sqrt_bounds.1,mix_sqrt_bounds.2]
theorem mixWS : mixW (Real.sqrt 6)*mixP (Real.sqrt 6)=mixS (Real.sqrt 6) := by
 unfold mixW mixP mixS
 nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ)≤6)]

/-- Mixture of two equal-mean Bernoulli laws; the zero atoms coalesce. -/
def mixLaw (w p e : ℝ) (w0 : 0≤w) (w1 : w≤1) (p0 : 0<p) (p1 : p≤1) (e0 : 0<e) (e1 : e≤1) : Law 3 where
 p := fun i=>if i=0 then 1-w*p-(1-w)*e else if i=1 then w*p else (1-w)*e
 x := fun i=>if i=0 then 0 else if i=1 then 1/p else 1/e
 pp := by
   intro i
   fin_cases i
   · simp
     have A := mul_le_mul_of_nonneg_left p1 w0
     have B := mul_le_mul_of_nonneg_left e1 (sub_nonneg.2 w1)
     linarith only [A,B]
   · simp
     exact mul_nonneg w0 p0.le
   · simp [mixFin3two_ne_zero,mixFin3two_ne_one]
     exact mul_nonneg (sub_nonneg.2 w1) e0.le
 xp := by intro i; fin_cases i <;> simp [mixFin3two_ne_zero,mixFin3two_ne_one,p0.le,e0.le]
 mass := by simp [Fin.sum_univ_three,mixFin3two_ne_zero,mixFin3two_ne_one]; ring

theorem mixLaw_mu (w p e : ℝ) (w0 : 0≤w) (w1 : w≤1) (p0 : 0<p) (p1 : p≤1) (e0 : 0<e) (e1 : e≤1) :
 mu (mixLaw w p e w0 w1 p0 p1 e0 e1)=1 := by
 simp [mu,mixLaw,Fin.sum_univ_three,mixFin3two_ne_zero,mixFin3two_ne_one]
 field_simp [p0.ne',e0.ne'] <;> ring

def mixStage (w p e t : ℝ) := w*eq4BernW p t+(1-w)*eq4BernW e t

theorem eq4_bern_stage_eval (p t : ℝ) (p0 : 0<p) (p1 : p≤1) :
 eq4BernW p t=(1-p)*t+p*max (1/p) t := by
 unfold eq4BernW
 have E : p*(1/p)=1 := by field_simp [p0.ne']
 rcases le_total (1/p) t with h|h
 · rw [max_eq_right h,max_eq_left (by nlinarith only [mul_le_mul_of_nonneg_left h p0.le,E])]
   ring
 · rw [max_eq_left h,max_eq_right (by nlinarith only [mul_le_mul_of_nonneg_left h p0.le,E])]
   linarith only [E]

theorem mixLaw_stop (w p e t : ℝ) (w0 : 0≤w) (w1 : w≤1) (p0 : 0<p) (p1 : p≤1) (e0 : 0<e) (e1 : e≤1) (ht : 0≤t) :
 stop (mixLaw w p e w0 w1 p0 p1 e0 e1) t=mixStage w p e t := by
 simp [stop,mixLaw,Fin.sum_univ_three,mixFin3two_ne_zero,mixFin3two_ne_one,max_eq_right ht,mixStage]
 rw [eq4_bern_stage_eval p t p0 p1,eq4_bern_stage_eval e t e0 e1]
 ring

theorem mixStage_nonneg (w p e t : ℝ) (w0 : 0≤w) (w1 : w≤1) (ht : 0≤t) : 0≤mixStage w p e t :=
 add_nonneg (mul_nonneg w0 (eq4BernW_nonneg p t ht)) (mul_nonneg (sub_nonneg.2 w1) (eq4BernW_nonneg e t ht))

theorem mixStage_limit_eq (t : ℝ) :
 mixStage (mixW (Real.sqrt 6)) (mixP (Real.sqrt 6)) 0 t=mixLim (Real.sqrt 6) t := by
 let r:=Real.sqrt (6:ℝ)
 let w:=mixW r
 let p:=mixP r
 have E : w*p=mixS r := mixWS
 have w0 : 0≤w := mixW_bounds.1
 have Z : eq4BernW 0 t=1+t := by unfold eq4BernW; rw [max_eq_right (by linarith)]; ring
 unfold mixStage mixLim mixA
 rw [Z]
 change w*eq4BernW p t+(1-w)*(1+t)=max (1-w+t) (1+(1-mixS r)*t)
 unfold eq4BernW
 rcases le_total t (1+(1-p)*t) with h|h
 · have K := mul_le_mul_of_nonneg_left h w0
   rw [max_eq_right h,max_eq_right (by nlinarith only [K,congrArg (fun x:ℝ=>x*t) E])]
   nlinarith only [congrArg (fun x:ℝ=>x*t) E]
 · have K := mul_le_mul_of_nonneg_left h w0
   rw [max_eq_left h,max_eq_left (by nlinarith only [K,congrArg (fun x:ℝ=>x*t) E])]
   ring

def mixedLimitB : Law 2 := rare 1 (mixB (Real.sqrt 6)) (by norm_num) mixB_bounds.1 mixB_bounds.2
def mixedLimitLaw (n : ℕ) : Law 3 :=
 mixLaw (mixW (Real.sqrt 6)) (mixP (Real.sqrt 6)) (eq4E n)
 mixW_bounds.1 mixW_bounds.2 mixP_bounds.1 mixP_bounds.2 (eq4E_pos n) (eq4E_le n)

theorem mixedLimit_means (n : ℕ) : mu mixedLimitB=1 ∧ mu (mixedLimitLaw n)=1 ∧ mu counterZ=1 :=
 ⟨eq4_rare_mu _ _ _,mixLaw_mu _ _ _ _ _ _ _ _ _,eq4_counter_mu⟩

theorem mixedLimit_payoffs (n : ℕ) :
 h4F (stop mixedLimitB) (stop (mixedLimitLaw n)) (stop counterZ) (stop counterZ)=
 h4F (eq4BernW (mixB (Real.sqrt 6))) (mixStage (mixW (Real.sqrt 6)) (mixP (Real.sqrt 6)) (eq4E n)) eq4D eq4D ∧
 r4F (stop mixedLimitB) (stop (mixedLimitLaw n)) (stop counterZ) (stop counterZ)=
 r4F (eq4BernW (mixB (Real.sqrt 6))) (mixStage (mixW (Real.sqrt 6)) (mixP (Real.sqrt 6)) (eq4E n)) eq4D eq4D := by
 apply four_panel_matches
 · exact eq4_rare_stop _ 0 mixB_bounds.1 mixB_bounds.2 le_rfl
 · exact mixLaw_stop _ _ _ 0 _ _ _ _ _ _ le_rfl
 · exact eq4_counter_stop 0
 · exact eq4_counter_stop 0
 · intro j
   exact eq4_rare_stop _ _ mixB_bounds.1 mixB_bounds.2
     (fourPanel_nonneg _ _ _ (fun t ht=>mixStage_nonneg _ _ _ t mixW_bounds.1 mixW_bounds.2 ht) eq4D_nonneg eq4D_nonneg j)
 · intro j
   exact mixLaw_stop _ _ _ _ _ _ _ _ _ _
     (fourPanel_nonneg _ _ _ (eq4BernW_nonneg _) eq4D_nonneg eq4D_nonneg j)
 · intro j; exact eq4_counter_stop _
 · intro j; exact eq4_counter_stop _

theorem eq4_mixed_limit_ratio :
 Tendsto (fun n=>h4F (stop mixedLimitB) (stop (mixedLimitLaw n)) (stop counterZ) (stop counterZ)/
   r4F (stop mixedLimitB) (stop (mixedLimitLaw n)) (stop counterZ) (stop counterZ))
   atTop (𝓝 (-1/2+3*Real.sqrt 6/5)) := by
 let r:=Real.sqrt (6:ℝ)
 have hr : r^2=6 := Real.sq_sqrt (by norm_num)
 let B := eq4BernW (mixB r)
 let M (e : ℝ) := mixStage (mixW r) (mixP r) e
 have T : Tendsto eq4E atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
 have H : Continuous (fun e=>h4F B (M e) eq4D eq4D) := by
   unfold B M h4F hF avgF pairF mixStage eq4BernW eq4D; fun_prop
 have R : Continuous (fun e=>r4F B (M e) eq4D eq4D) := by
   unfold B M r4F pairF mixStage eq4BernW eq4D; fun_prop
 have HT := (H.continuousAt (x:=0)).tendsto.comp T
 have RT := (R.continuousAt (x:=0)).tendsto.comp T
 have ML : M 0=mixLim r := by funext t; exact mixStage_limit_eq t
 have HH := eq4_mixed_limit_H r hr mix_sqrt_bounds.1 mix_sqrt_bounds.2
 have RR := eq4_mixed_limit_R r hr mix_sqrt_bounds.1 mix_sqrt_bounds.2
 change Tendsto (fun n=>h4F B (M (eq4E n)) eq4D eq4D) atTop (𝓝 (h4F B (M 0) eq4D eq4D)) at HT
 change Tendsto (fun n=>r4F B (M (eq4E n)) eq4D eq4D) atTop (𝓝 (r4F B (M 0) eq4D eq4D)) at RT
 rw [ML] at HT RT
 change _ at HH RR
 rw [HH] at HT
 rw [RR] at RT
 have Rp : 0<(55:ℝ)/134*r+45/67 := by linarith only [mix_sqrt_bounds.1]
 have Q : ((53:ℝ)/268*r+153/134)/((55:ℝ)/134*r+45/67)=-1/2+3*r/5 := by
   apply (div_eq_iff Rp.ne').2
   nlinarith only [hr]
 have L := HT.div RT Rp.ne'
 rw [Q] at L
 simpa only [(fun n=> (mixedLimit_payoffs n).1),(fun n=>(mixedLimit_payoffs n).2)] using L

#print axioms mixLaw_mu
#print axioms mixLaw_stop
#print axioms mixedLimit_means
#print axioms eq4_mixed_limit_ratio
end
end OrderValue
