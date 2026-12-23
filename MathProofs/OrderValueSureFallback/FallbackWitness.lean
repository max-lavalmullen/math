import MathProofs.OrderValueSureFallback.FallbackSmall
import MathProofs.OrderValueModel
namespace Fallback
open OrderValue ManySure Finset Filter Topology
noncomputable section

def lowLaw : Law 2 where
  p:=![9/20,11/20]
  x:=![0,20/11]
  pp:=by intro i;fin_cases i <;> norm_num
  xp:=by intro i;fin_cases i <;> norm_num
  mass:=by rw [Fin.sum_univ_two];norm_num
def highLaw : Law 2 where
  p:=![999/1000,1/1000]
  x:=![5803/11803,162319/319]
  pp:=by intro i;fin_cases i <;> norm_num
  xp:=by intro i;fin_cases i <;> norm_num
  mass:=by rw [Fin.sum_univ_two];norm_num

theorem low_mean : mu lowLaw=1 := by unfold mu lowLaw;rw [Fin.sum_univ_two];norm_num
theorem high_mean : mu highLaw=1 := by unfold mu highLaw;rw [Fin.sum_univ_two];norm_num

theorem stop_low (t : ℝ) (ht:0≤t) : stop lowLaw t=(9/20)*t+(11/20)*max (20/11) t := by
  unfold lowLaw stop
  rw [Fin.sum_univ_two]
  simp [max_eq_right ht]

theorem stop_high (t : ℝ) (ht:5803/11803≤t) (hv:t≤162319/319) :
    stop highLaw t=(999/1000)*t+162319/319000 := by
  unfold highLaw stop
  rw [Fin.sum_univ_two]
  simp [max_eq_right ht,max_eq_left hv]
  ring

def witnessMaps {n : ℕ} (a b c : Fin n) (i : Fin n) : ℝ→ℝ :=
    if i=a∨i=b then stop lowLaw else if i=c then stop highLaw else sure

theorem witnessMaps_a {n : ℕ} (a b c : Fin n) : witnessMaps a b c a=stop lowLaw := by simp [witnessMaps]
theorem witnessMaps_b {n : ℕ} (a b c : Fin n) : witnessMaps a b c b=stop lowLaw := by simp [witnessMaps]
theorem witnessMaps_c {n : ℕ} (a b c : Fin n) (hac:a≠c) (hbc:b≠c) :
    witnessMaps a b c c=stop highLaw := by simp [witnessMaps,Ne.symm hac,Ne.symm hbc]

theorem witness_base_values {n : ℕ} (a b c : Fin n) (hab:a≠b) (hac:a≠c) (hbc:b≠c) :
    baseHidden (witnessMaps a b c) {a,b,c}=123258317/63800000 ∧
    baseRevealed (witnessMaps a b c) {a,b,c}=249773107/127600000 := by
  rw [hidden_three _ _ _ _ hab hac hbc,revealed_three _ _ _ _ hab hac hbc,
    witnessMaps_a,witnessMaps_b,witnessMaps_c _ _ _ hac hbc]
  constructor <;> norm_num [lowLaw,highLaw,stop,Fin.sum_univ_two,max_def]

theorem witness_stageOK {n : ℕ} (a b c : Fin n) : stageOK (witnessMaps a b c) := by
  intro i u v huv
  unfold witnessMaps
  split_ifs
  · exact ⟨sub_nonneg.mpr (stop_mono lowLaw huv),by linarith [TwoSureSharp.stop_lip_right lowLaw u v huv]⟩
  · exact ⟨sub_nonneg.mpr (stop_mono highLaw huv),by linarith [TwoSureSharp.stop_lip_right highLaw u v huv]⟩
  · exact sure_stage_OK u v huv

theorem witness_stage_cv {n : ℕ} (a b c : Fin n) (i : Fin n) : ConvexOn ℝ Set.univ (witnessMaps a b c i) := by
  unfold witnessMaps
  split_ifs
  · exact finite_stage_cv lowLaw
  · exact finite_stage_cv highLaw
  · exact sure_stage_cv

theorem witness_stage_ge {n : ℕ} (a b c : Fin n) (i : Fin n) (t : ℝ) : 1≤witnessMaps a b c i t := by
  unfold witnessMaps
  split_ifs
  · rw [←low_mean];exact stop_ge_mu lowLaw t
  · rw [←high_mean];exact stop_ge_mu highLaw t
  · exact le_max_left _ _

theorem witness_stage_law {n : ℕ} (a b c : Fin n) (i : Fin n) :
    ∃ X : Law 2, mu X=1 ∧ stop X=witnessMaps a b c i := by
  by_cases H:i=a∨i=b
  · exact ⟨lowLaw,low_mean,by simp [witnessMaps,H]⟩
  · by_cases C:i=c
    · exact ⟨highLaw,high_mean,by unfold witnessMaps;rw [if_neg H,if_pos C]⟩
    · let X : Law 2 := ⟨![1,0],![1,1],by intro j;fin_cases j <;> norm_num,
        by intro j;fin_cases j <;> norm_num,by rw [Fin.sum_univ_two];norm_num⟩
      refine ⟨X,?_,?_⟩
      · unfold mu X;rw [Fin.sum_univ_two];norm_num
      · funext t
        unfold stop X witnessMaps
        rw [Fin.sum_univ_two]
        simp [H,C,sure]

theorem witness_bound {n : ℕ} (a b c : Fin n) (hab:a≠b) (hac:a≠c) (hbc:b≠c) :
    |hiddenOrder (witnessMaps a b c)/revealedOrder (witnessMaps a b c)-246516634/249773107|≤3/(n:ℝ) := by
  let p (i : Fin n) := i=a∨i=b∨i=c
  have E : (Finset.univ : Finset (Fin n)).filter p={a,b,c}:=by ext i;simp [p]
  have C : ({a,b,c}:Finset (Fin n)).card=3:=by simp [hab,hac,hbc,card_insert_of_notMem]
  have no : ∀ i,¬p i→witnessMaps a b c i=sure := by
    intro i hi
    have H : ¬(i=a∨i=b):=by intro h;exact hi (by rcases h with h|h;exact Or.inl h;exact Or.inr (Or.inl h))
    have J : i≠c:=by intro h;exact hi (Or.inr (Or.inr h))
    simp [witnessMaps,H,J]
  have Q:=complete_ratio_bound (witnessMaps a b c) (witness_stageOK a b c)
    (witness_stage_cv a b c) (witness_stage_ge a b c) p no Finset.univ ⟨a,mem_univ _⟩
  rw [E,C,card_univ,Fintype.card_fin,avg_revealed_eq] at Q
  change |baseHidden (witnessMaps a b c) {a,b,c}/baseRevealed (witnessMaps a b c) {a,b,c}-
    hiddenOrder (witnessMaps a b c)/revealedOrder (witnessMaps a b c)|≤(3:ℝ)/(n:ℝ) at Q
  rw [(witness_base_values a b c hab hac hbc).1,(witness_base_values a b c hab hac hbc).2] at Q
  norm_num at Q
  rw [abs_sub_comm]
  exact Q

#print axioms witness_stage_law
#print axioms witness_bound
end
end Fallback
