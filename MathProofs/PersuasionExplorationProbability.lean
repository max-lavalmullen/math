import MathProofs.PersuasionProbeHistoryLaw

/-! The exact budget charges a real exploration round exactly when the
observed prefix still has an outstanding probe. Sum those unconditional
event probabilities over the horizon and recover the same retry
recurrence, with no optional-stopping approximation. -/
namespace JointPriorBiasPersuasion
open QueryPlan Set
universe uI uY uR
variable {I : Type uI} [Fintype I] {Y : Type uY} {R : Type uR}

def exploresAtPrefix (label : NormalizedProbe I → Y) (p : Cursor (NormalizedProbe I) Y R)
    (h : ProbeHistory I) : ℝ :=
  if (currentQuery (recordProbeHistory label p h)).isSome then 1 else 0

def probeExplorationProbability (μ : I → ℝ) (label : NormalizedProbe I → Y) (t : ℕ)
    (p : Cursor (NormalizedProbe I) Y R) : ℝ :=
  sampleProbeHistories μ label t p (exploresAtPrefix label p)

theorem recordProbeHistory_done (label : NormalizedProbe I → Y) (n : ℕ) (r : R) (h : ProbeHistory I) :
    recordProbeHistory label ⟨n,.done r⟩ h=⟨n,.done r⟩ := by
  induction h with
  | nil => rfl
  | cons e h ih =>
    rw [recordProbeHistory]
    have H : stepProbeHistory label (⟨n,.done r⟩ : Cursor (NormalizedProbe I) Y R) e.2=⟨n,.done r⟩ := by
      cases n <;> cases e.2 <;> rfl
    rw [H,ih]

theorem explorationProbability_done (μ : I→ℝ) (hμ1 : ∑ i,μ i=1)
    (label : NormalizedProbe I → Y) (t n : ℕ) (r : R) :
    probeExplorationProbability μ label t ⟨n,.done r⟩=0 := by
  unfold probeExplorationProbability
  have h : exploresAtPrefix label (⟨n,.done r⟩ : Cursor (NormalizedProbe I) Y R) = fun _ ↦ 0 := by
    funext h
    rw [exploresAtPrefix,recordProbeHistory_done]
    rfl
  rw [h,sampleProbeHistories_const μ hμ1]

theorem explorationProbability_zero_ask (μ : I→ℝ) (label : NormalizedProbe I → Y)
    (k : ℕ) (q : NormalizedProbe I) (next : Y → QueryPlan (NormalizedProbe I) Y R k) :
    probeExplorationProbability μ label 0 ⟨k+1,.ask q next⟩=1 := rfl

theorem explorationProbability_succ_ask (μ : I→ℝ) (hμ1 : ∑ i,μ i=1)
    (label : NormalizedProbe I → Y) (t k : ℕ) (q : NormalizedProbe I)
    (next : Y → QueryPlan (NormalizedProbe I) Y R k) :
    probeExplorationProbability μ label (t+1) ⟨k+1,.ask q next⟩=
      (1-signalMass μ q.val)*probeExplorationProbability μ label t ⟨k+1,.ask q next⟩+
        signalMass μ q.val*probeExplorationProbability μ label t ⟨k,next (label q)⟩ := by
  let p : Cursor (NormalizedProbe I) Y R := ⟨k+1,.ask q next⟩
  let p' : Cursor (NormalizedProbe I) Y R := ⟨k,next (label q)⟩
  have hf (i : I) (h : ProbeHistory I) :
      exploresAtPrefix label p ((i,false)::h)=exploresAtPrefix label p h := rfl
  have ht (i : I) (h : ProbeHistory I) :
      exploresAtPrefix label p ((i,true)::h)=exploresAtPrefix label p' h := rfl
  change probeExplorationProbability μ label (t+1) p=_
  rw [probeExplorationProbability,sampleProbeHistories]
  change (∑ i, μ i*((1-q.val i)*sampleProbeHistories μ label t p (fun h ↦ exploresAtPrefix label p ((i,false)::h))+
    q.val i*sampleProbeHistories μ label t p' (fun h ↦ exploresAtPrefix label p ((i,true)::h))))=_
  simp only [hf,ht]
  let x := probeExplorationProbability μ label t p
  let y := probeExplorationProbability μ label t p'
  change (∑ i, μ i*((1-q.val i)*x+q.val i*y))=(1-signalMass μ q.val)*x+signalMass μ q.val*y
  calc
    _ = ∑ i, ((μ i-μ i*q.val i)*x+(μ i*q.val i)*y) := by
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ = _ := by simp only [Finset.sum_add_distrib,← Finset.sum_mul,Finset.sum_sub_distrib,hμ1,signalMass]

theorem sum_probeExplorationProbability (μ : I→ℝ) (hμ1 : ∑ i,μ i=1)
    (label : NormalizedProbe I → Y) (n : ℕ) (p : Cursor (NormalizedProbe I) Y R) :
    (∑ t∈Finset.range n,probeExplorationProbability μ label t p)=
      expectedNormalizedProbeRounds μ label n p.2 := by
  induction n generalizing p with
  | zero => simp [expectedNormalizedProbeRounds,expectedProbeRounds]
  | succ n ih =>
    rcases p with ⟨k,pa⟩
    cases pa with
    | done => simp [explorationProbability_done μ hμ1,expectedNormalizedProbeRounds,expectedProbeRounds]
    | @ask k q next =>
      rw [Finset.sum_range_succ',explorationProbability_zero_ask]
      simp only [explorationProbability_succ_ask μ hμ1,Finset.sum_add_distrib,← Finset.mul_sum,ih,
        expectedNormalizedProbeRounds,expectedProbeRounds]
      ring

#print axioms explorationProbability_succ_ask
#print axioms sum_probeExplorationProbability
end JointPriorBiasPersuasion
