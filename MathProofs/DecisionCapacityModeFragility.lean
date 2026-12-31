import MathProofs.DecisionCapacityModeSeparation
namespace DecisionCapacity
open Finset DecisionChannelCoverage
noncomputable section
variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Equality of every scalar histogram statistic for level-noise laws of equal support size. -/
theorem levelNoise_histogram (S T : Finset G) (H : S.card=T.card) (a δ : ℝ) (f : ℝ→ℝ) :
    (∑ x:G,f (levelNoise S a δ x))=∑ x:G,f (levelNoise T a δ x) := by
  classical
  have E (B : Finset G) : (∑ x:G,f (levelNoise B a δ x))=
      (B.card:ℝ)*f (a+δ)+(Fintype.card G-B.card:ℕ)*f a := by
    have J(x:G): f (levelNoise B a δ x)=if x∈B then f (a+δ) else f a := by
      unfold levelNoise;split_ifs <;> simp_all
    simp_rw [J,sum_ite,sum_const,nsmul_eq_mul]
    simp [card_filter]
    left
    calc
      _ = ∑ x:G,if x∈Bᶜ then (1:ℝ) else 0 := by
        apply sum_congr rfl;intro x _;by_cases h:x∈B <;> simp [h]
      _ = ∑ x∈(univ.filter (fun x:G=>x∈Bᶜ)),(1:ℝ) := (sum_filter _ _).symm
      _ = _ := by
        have J : (univ.filter (fun x:G=>x∈Bᶜ))=Bᶜ:=by ext x;simp
        rw [J,sum_const,nsmul_eq_mul,mul_one,card_compl]
  rw [E,E,H]

def spikeNoise (δ:ℝ) (x:G) : ℝ:=levelNoise ({0}:Finset G) ((1-δ)/(Fintype.card G:ℝ)) δ x
def spikePeak (δ:ℝ) : ℝ:=(1-δ)/(Fintype.card G:ℝ)+δ

theorem spikeNoise_normalized (δ:ℝ) (D : 0≤δ) (U : δ≤1) :
    (∀ x:G,0≤spikeNoise δ x)∧(∑ x:G,spikeNoise δ x=1)∧
    (∀ x:G,spikeNoise δ x≤spikePeak (G:=G) δ) := by
  have P:(0:ℝ)<Fintype.card G:=by exact_mod_cast Fintype.card_pos
  have B:0≤(1-δ)/(Fintype.card G:ℝ):=div_nonneg (by linarith) P.le
  constructor
  · intro x;unfold spikeNoise levelNoise;split <;> simp <;> linarith
  · constructor
    · unfold spikeNoise;rw [levelNoise_total];simp only [card_singleton,Nat.cast_one,mul_one]
      field_simp <;> ring
    · intro x;unfold spikeNoise spikePeak levelNoise;split <;> simp <;> linarith

theorem spike_strict_mode (δ:ℝ) (D:0 < δ) (y:G) :
    spikeNoise δ y=spikePeak (G:=G) δ ↔ y=0 := by
  unfold spikeNoise spikePeak levelNoise
  by_cases h:y=0 <;> simp [h] <;> linarith

theorem spike_saturation_requires_full_alphabet {Z:Type} [Fintype Z] [DecidableEq Z] [Nonempty Z]
    (δ:ℝ) (D:0 < δ) (U:δ≤1)
    (H : SharedPass (Z:=Z) (hammingWeighted (spikeNoise (G:=G) δ)) (spikePeak (G:=G) δ)) :
    Fintype.card G≤Fintype.card Z :=
  strict_mode_card (spikeNoise δ) (spikePeak δ) 0 (spikeNoise_normalized δ D.le U).2.2 (spike_strict_mode δ D) H

theorem zero_spike_one_symbol :
    SharedPass (Z:=Fin 1) (hammingWeighted (spikeNoise (G:=G) 0)) (spikePeak (G:=G) 0) := by
  apply (weighted_mode_capacity_saturation _ _ (spikeNoise_normalized 0 (by norm_num) (by norm_num)).2.2).2
  refine ⟨fun _=>0,fun x=>⟨0,?_⟩⟩
  unfold spikeNoise spikePeak levelNoise
  simp

theorem spike_full_alphabet (δ:ℝ) (D:0≤δ) (U:δ≤1) :
    ExactPass (Z:=G) (hammingWeighted (spikeNoise (G:=G) δ)) (spikePeak (G:=G) δ) := by
  apply full_mode_exact _ _ (spikeNoise_normalized δ D U).2.2
  refine ⟨0,?_⟩
  unfold spikeNoise spikePeak levelNoise
  simp

#print axioms levelNoise_histogram
#print axioms spikeNoise_normalized
#print axioms spike_saturation_requires_full_alphabet
#print axioms zero_spike_one_symbol
#print axioms spike_full_alphabet
end
end DecisionCapacity
