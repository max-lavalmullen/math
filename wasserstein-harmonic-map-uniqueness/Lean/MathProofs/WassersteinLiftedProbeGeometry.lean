import MathProofs.WassersteinBadChordCollar
import MathProofs.WassersteinUnitBallIsotropy
import Mathlib.Tactic.Linarith

open MeasureTheory Set
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean (d+1)

def liftedPairs (Ω U : Set E) (t : ℝ) : Set (E×E) :=
  {p | p.1 ∈ chordCollar Ω t ∧ p.1 ∈ U ∧ p.2 ∈ sourceBall (d+1) ∧ p.1+t • p.2 ∈ Ω}

theorem liftedPairs_measurable {Ω U : Set E} (oΩ : IsOpen Ω) (mU : MeasurableSet U) (t : ℝ) :
    MeasurableSet (liftedPairs Ω U t) :=
  ((chordCollar_measurable oΩ t).preimage measurable_fst).inter
    ((mU.preimage measurable_fst).inter (((sourceBall_compact (d+1)).measurableSet.preimage measurable_snd).inter
      (oΩ.measurableSet.preimage (measurable_fst.add (measurable_snd.const_smul t)))))

def liftTrace1 (e : E) (t : ℝ) (p : ℝ×E) : E := (p.1*t) • e
def liftTrace2 (e : E) (t : ℝ) (p : ℝ×E) : E := t • e+(p.1*t) • p.2
def liftTrace3 (e : E) (t : ℝ) (p : ℝ×E) : E := t • p.2+(p.1*t) • e

theorem liftedThreeProbe_reach {Ω U : Set E} {t : ℝ} (ht : 0 ≤ t) (e : E)
    (lifted : ∀ p ∈ liftedPairs Ω U t,
      straightInterior Ω p.1 (t • e) ∧ straightInterior Ω (p.1+t • e) (t • p.2) ∧
      straightInterior Ω (p.1+t • p.2) (t • e))
    {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) {p : E×E} (hp : p ∈ liftedPairs Ω U t) :
    p.1+liftTrace1 e t (u,p.2) ∈ chordCollar Ω ((‖e‖+2)*t) ∧
    p.1+liftTrace2 e t (u,p.2) ∈ chordCollar Ω ((‖e‖+2)*t) ∧
    p.1+liftTrace3 e t (u,p.2) ∈ chordCollar Ω ((‖e‖+2)*t) := by
  obtain ⟨h₁,h₂,h₃⟩ := lifted p hp
  have ib : ‖p.2‖ ≤ 1 := by
    have h : p.2 ∈ sourceBall (d+1) := hp.2.2.1
    simpa only [sourceBall,Metric.mem_closedBall,dist_zero_right] using h
  have N (z : E) : ‖(u*t) • z‖ ≤ ‖z‖*t := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hu.1 ht),mul_comm ‖z‖ t]
    exact mul_le_mul_of_nonneg_right (by nlinarith [mul_le_mul_of_nonneg_right hu.2 ht]) (norm_nonneg _)
  have Z : ‖p.2‖*t ≤ t := by simpa using mul_le_mul_of_nonneg_right ib ht
  have Eq : t+(‖e‖+1)*t = (‖e‖+2)*t := by ring
  have C (w : E) (hw : p.1+w ∈ Ω) (nw : ‖w‖ ≤ (‖e‖+1)*t) :
      p.1+w ∈ chordCollar Ω ((‖e‖+2)*t) := by
    rw [← Eq]
    exact chordCollar_translate hp.1 hw (by simpa only [add_sub_cancel_left] using nw)
  refine ⟨C _ (by simpa only [liftTrace1,smul_smul] using h₁ u hu)
    ((N _).trans (by linarith)), C _ ?_ ?_, C _ ?_ ?_⟩
  · simpa only [liftTrace2,← add_assoc,smul_smul] using h₂ u hu
  · change ‖t • e+(u*t) • p.2‖ ≤ _
    rw [add_mul,one_mul]
    exact (norm_add_le _ _).trans (add_le_add
      (by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht,mul_comm])
      ((N _).trans Z))
  · simpa only [liftTrace3,← add_assoc,smul_smul] using h₃ u hu
  · change ‖t • p.2+(u*t) • e‖ ≤ _
    rw [add_mul,one_mul,add_comm (‖e‖*t) t]
    exact (norm_add_le _ _).trans (add_le_add
      ((show ‖t • p.2‖ ≤ ‖p.2‖*t by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht,mul_comm]).trans Z)
      (N _))

#print axioms liftedPairs_measurable
#print axioms liftedThreeProbe_reach
end
end WassersteinHarmonicMapUniqueness
