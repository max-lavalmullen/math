import MathProofs.PersuasionExplorationProbability
import MathProofs.PersuasionEmpiricalHistoryLaw
import MathProofs.PersuasionPolicyRegretAssembly

/-! Unconditional regret accounting on the actual finite history
functional. A stopped history still contributes its ordinary fresh
state frequencies, so the empirical bad event uses the same fixed-time
Hoeffding bound as if no search had been run. -/
namespace JointPriorBiasPersuasion
open Set QueryPlan
noncomputable section
variable {I Y R : Type*} [Fintype I]

theorem sampleProbeHistories_mono (μ : I → ℝ) (hμ : ∀ i,0≤μ i)
    (label : NormalizedProbe I → Y) (n : ℕ) (p : Cursor (NormalizedProbe I) Y R)
    (f g : ProbeHistory I → ℝ) (h : ∀ x,x.length=n → f x≤g x) :
    sampleProbeHistories μ label n p f≤sampleProbeHistories μ label n p g := by
  induction n generalizing p f g with
  | zero => exact h [] rfl
  | succ n ih =>
    rw [sampleProbeHistories,sampleProbeHistories]
    apply Finset.sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (hμ i)
    split
    · exact ih _ _ _ (fun x hx ↦ h _ (by simp [hx]))
    · rename_i q hq
      refine add_le_add (mul_le_mul_of_nonneg_left (ih _ _ _ (fun x hx ↦ h _ (by simp [hx]))) ?_)
        (mul_le_mul_of_nonneg_left (ih _ _ _ (fun x hx ↦ h _ (by simp [hx]))) (q.property.1 i))
      exact sub_nonneg.mpr (likelihood_probe_mem_unit q.property i).2

theorem sampleProbeHistories_smul (μ : I → ℝ) (label : NormalizedProbe I → Y)
    (n : ℕ) (p : Cursor (NormalizedProbe I) Y R) (f : ProbeHistory I → ℝ) (c : ℝ) :
    sampleProbeHistories μ label n p (fun x ↦ c*f x)=c*sampleProbeHistories μ label n p f := by
  induction n generalizing p f with
  | zero => rfl
  | succ n ih =>
    rw [sampleProbeHistories,sampleProbeHistories,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    split <;> simp only [ih] <;> ring

theorem empiricalTrace_is_prior [MeasurableSpace I] [MeasurableSingletonClass I]
    (h : List I) (hne : 0<h.length) :
    (∀ i,0≤empiricalTrace h i) ∧ ∑ i,empiricalTrace h i=1 := by
  classical
  have hPos : (0:ℝ)<(h.length:ℝ) := by exact_mod_cast hne
  have hS (i : I) : 0≤(h.map (stateIndicator i)).sum := by
    apply List.sum_nonneg
    intro x hx
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hx
    by_cases hki : k=i <;> simp [stateIndicator,hki]
  have hSum : ∑ i,(h.map (stateIndicator i)).sum=(h.length:ℝ) := by
    clear hne hPos hS
    induction h with
    | nil => simp
    | cons a as ih =>
      have ha : (∑ i,stateIndicator i a)=1 := by
        rw [Finset.sum_eq_single a]
        · simp [stateIndicator]
        · intro b _ hb
          simp [stateIndicator,Ne.symm hb]
        · simp
      simp only [List.map_cons,List.sum_cons,Finset.sum_add_distrib,ha,ih,List.length_cons,
        Nat.cast_add,Nat.cast_one,add_comm]
  refine ⟨fun i ↦ div_nonneg (hS i) hPos.le,?_⟩
  simp only [empiricalTrace,← Finset.sum_div,hSum,div_self hPos.ne']

theorem history_regret_bound_split (μ : I → ℝ) (hμ : ∀ i,0≤μ i) (hμ1 : ∑ i,μ i=1)
    (label : NormalizedProbe I → Y) (p : Cursor (NormalizedProbe I) Y R)
    (T : ℕ) (hT : 1≤T) (r : ℕ → ProbeHistory I → ℝ)
    (bad : ℕ → ProbeHistory I → Bool) (B C K D s : ℝ)
    (hB : 0≤B) (hC : 0≤C) (hK : 0≤K) (hD : 0≤D) (hs : 0<s) (hs1 : s≤1)
    (hcap : ∀ t h, h.length=t → r t h≤B)
    (hgood : ∀ t h, h.length=t → exploresAtPrefix label p h=0 → bad t h=false → r t h≤C/(T:ℝ))
    (hexplore : expectedNormalizedProbeRounds μ label T p.2≤K*Real.log (2*(T:ℝ)))
    (hbad : ∀ t∈Finset.range T,
      sampleProbeHistories μ label t p (fun h ↦ if bad t h then 1 else 0)≤D*(1-s)^t) :
    ∑ t∈Finset.range T,sampleProbeHistories μ label t p (r t)≤
      (B*K+(C+B*D/s)/Real.log 2)*Real.log (2*(T:ℝ)) := by
  have hT0 : (0:ℝ)<(T:ℝ) := by exact_mod_cast (show 0<T by omega)
  have hC0 : 0≤C/(T:ℝ) := div_nonneg hC hT0.le
  have hAt (t : ℕ) (ht : t∈Finset.range T) :
      sampleProbeHistories μ label t p (r t) ≤
      B*probeExplorationProbability μ label t p + (C/(T:ℝ)+B*(D*(1-s)^t)) := by
    let z : ProbeHistory I → ℝ := fun h ↦ if bad t h then 1 else 0
    have H : sampleProbeHistories μ label t p (r t)≤
        sampleProbeHistories μ label t p (fun h ↦
          B*exploresAtPrefix label p h+(C/(T:ℝ)+B*z h)) := by
      apply sampleProbeHistories_mono μ hμ
      intro h hlen
      have cap := hcap t h hlen
      cases he : currentQuery (recordProbeHistory label p h) <;> cases hb : bad t h
      all_goals try simp only [exploresAtPrefix,he,Option.isSome_none,Option.isSome_some,
        Bool.false_eq_true,if_false,if_true,mul_zero,mul_one,zero_add,z,hb]
      · have hg := hgood t h hlen (by simp [exploresAtPrefix,he]) hb
        linarith
      · linarith
      · linarith
      · linarith
    rw [sampleProbeHistories_add,sampleProbeHistories_add,sampleProbeHistories_smul,
      sampleProbeHistories_smul,sampleProbeHistories_const μ hμ1] at H
    exact H.trans (add_le_add_left (add_le_add_left (mul_le_mul_of_nonneg_left (hbad t ht) hB) _) _)
  have H := Finset.sum_le_sum hAt
  rw [Finset.sum_add_distrib,← Finset.mul_sum,sum_probeExplorationProbability μ hμ1] at H
  have hG := sum_exploitation_regret_bound T (fun t ↦ C/(T:ℝ)+B*(D*(1-s)^t))
    (fun t ↦ D*(1-s)^t) hs hs1 hB hD (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl)
  have hCeq : (T:ℝ)*(C/(T:ℝ))=C := by field_simp [hT0.ne']
  rw [hCeq] at hG
  let L := Real.log (2*(T:ℝ))
  have hlog0 : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hlog : Real.log 2≤L := by
    apply Real.log_le_log (by norm_num)
    have H1 : (1:ℝ)≤(T:ℝ) := by exact_mod_cast hT
    linarith
  have hPart : C+B*D/s≤((C+B*D/s)/Real.log 2)*L := by
    have hNon : 0≤C+B*D/s := by positivity
    calc
      _ = (C+B*D/s)*1 := by ring
      _ ≤ (C+B*D/s)*(L/Real.log 2) := mul_le_mul_of_nonneg_left
        ((le_div_iff₀ hlog0).mpr (by simpa using hlog)) hNon
      _ = _ := by ring
  have hE := mul_le_mul_of_nonneg_left hexplore hB
  change (∑ t∈Finset.range T,sampleProbeHistories μ label t p (r t)) ≤
    (B*K+(C+B*D/s)/Real.log 2)*L
  nlinarith only [H,hE,hG,hPart]

#print axioms sampleProbeHistories_mono
#print axioms empiricalTrace_is_prior
#print axioms history_regret_bound_split
end
end JointPriorBiasPersuasion
