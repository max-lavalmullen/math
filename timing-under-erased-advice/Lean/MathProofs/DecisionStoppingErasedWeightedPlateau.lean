import MathProofs.DecisionStoppingAdviceMaxWeights
namespace DecisionStoppingErasedAdvice
open Finset DecisionStoppingAdvice
noncomputable section

def weightedGain (r p : ℝ) (M t d : ℕ) : ℝ :=
  (p*((M:ℝ)-1)*r^d+1)/((t:ℝ)*r^d+geoPrefix r d)
def weightedFirst (r p : ℝ) (M t d : ℕ) :=
  (t:ℝ)*weightedGain r p M t d-p*((M:ℝ)-1)

theorem weighted_properties (r p : ℝ) (R : 1 ≤ r) (P : 0 ≤ p) (PU : p ≤ 1)
    (M t d : ℕ) (M0 : 0 < M) (Mt : M ≤ t) :
    let g:=weightedGain r p M t d
    let z:=weightedFirst r p M t d
    0 < g ∧ g ≤ 1 ∧
    (0 ≤ z ↔ p*((M:ℝ)-1)*geoPrefix r d ≤ t) ∧
    (z ≤ g ↔ (t:ℝ)-1 ≤ p*((M:ℝ)-1)*geoPrefix r (d+1)) ∧
    r^d*z+geoPrefix r d*g=1 ∧
    (g ≤ p ↔ 1 ≤ p*(((t:ℝ)-(M:ℝ)+1)*r^d+geoPrefix r d)) := by
  dsimp only
  have RP : 0 < r := by linarith
  have T : 0 < (t:ℝ) := by exact_mod_cast (lt_of_lt_of_le M0 Mt)
  have AM : (1:ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
  have MM : (M:ℝ) ≤ t := by exact_mod_cast Mt
  have Ppow : 1 ≤ r^d := one_le_pow₀ R
  have PN : 0 ≤ r^d := pow_nonneg RP.le _
  have SN : 0 ≤ geoPrefix r d := geoPrefix_nonneg r RP.le d
  have D : 0 < (t:ℝ)*r^d+geoPrefix r d := by positivity
  have H : 0 ≤ p*((M:ℝ)-1) := mul_nonneg P (sub_nonneg.mpr AM)
  have U : p*((M:ℝ)-1) ≤ (t:ℝ)-1 := by nlinarith [mul_nonneg (sub_nonneg.mpr PU) (sub_nonneg.mpr AM)]
  refine ⟨div_pos (by positivity : 0 < p*((M:ℝ)-1)*r^d+1) D,?_,?_,?_,?_,?_⟩
  · unfold weightedGain
    apply (div_le_iff₀ D).2
    nlinarith [mul_nonneg (sub_nonneg.mpr U) PN]
  · have E : weightedFirst r p M t d =
      ((t:ℝ)-p*((M:ℝ)-1)*geoPrefix r d)/((t:ℝ)*r^d+geoPrefix r d) := by
      unfold weightedFirst weightedGain;field_simp;ring
    rw [E,le_div_iff₀ D,zero_mul,sub_nonneg]
  · have E : weightedFirst r p M t d-weightedGain r p M t d =
        ((t:ℝ)-1-p*((M:ℝ)-1)*geoPrefix r (d+1))/((t:ℝ)*r^d+geoPrefix r d) := by
        unfold weightedFirst weightedGain;rw [geoPrefix_succ];field_simp;ring
    rw [←sub_nonpos,E,div_le_iff₀ D,zero_mul,sub_nonpos]
  · unfold weightedFirst weightedGain
    field_simp
    ring
  · unfold weightedGain
    rw [div_le_iff₀ D]
    constructor <;> intro H <;> linarith only [H]

theorem weighted_plateau_exists (r p : ℝ) (R : 1 ≤ r) (P : 0 < p) (PU : p ≤ 1)
    (N M : ℕ) (M1 : 1 < M) (MN : M ≤ N)
    (Reg : 1 ≤ p*geoPrefix r (N-M+1)) :
    ∃ d ≤ N-M, 0 ≤ weightedFirst r p M (N-d) d ∧ weightedFirst r p M (N-d) d ≤ weightedGain r p M (N-d) d ∧
    weightedGain r p M (N-d) d ≤ p := by
  classical
  let J := (range (N-M+1)).filter (fun d=>p*((M:ℝ)-1)*geoPrefix r d ≤ (N-d:ℕ))
  have JN : J.Nonempty := ⟨0,by simp [J,geoPrefix]⟩
  let d:=J.max' JN
  have Hd:=J.max'_mem JN
  have H1 : d ≤ N-M := by have:=mem_range.mp (mem_filter.mp Hd).1;omega
  have H2 : p*((M:ℝ)-1)*geoPrefix r d ≤ (N-d:ℕ) := (mem_filter.mp Hd).2
  have T : M ≤ N-d := by omega
  obtain ⟨_,_,A,B,_,C⟩ := weighted_properties r p R P.le PU M (N-d) d (by omega) T
  refine ⟨d,H1,A.mpr H2,B.mpr ?_,C.mpr ?_⟩
  · by_cases h : d=N-M
    · have E : N-d=M := by omega
      rw [E,h]
      have Hm : 0 ≤ (M:ℝ)-1 := by
        have X : (1:ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
        linarith
      nlinarith [mul_nonneg (sub_nonneg.mpr Reg) Hm]
    · have D : d+1 < N-M+1 := by omega
      have X : d+1∉J := fun hx=>by have:=J.le_max' _ hx;omega
      have Y : ¬p*((M:ℝ)-1)*geoPrefix r (d+1) ≤ (N-(d+1):ℕ) := fun h=>X (mem_filter.mpr ⟨mem_range.mpr D,h⟩)
      have E : ((N-d:ℕ):ℝ)-1=(N-(d+1):ℕ) := by rw [show N-(d+1)=N-d-1 by omega,Nat.cast_sub (by omega : 1 ≤ N-d),Nat.cast_one]
      rw [E];exact (lt_of_not_ge Y).le
  · have T' : (M:ℝ) ≤ (N-d:ℕ) := by exact_mod_cast T
    have Hm : 0 < (M:ℝ)-1 := by
      have X : (1:ℝ) < M := by exact_mod_cast M1
      linarith
    have V : 1 ≤ p*geoPrefix r (d+1) := by
      by_cases h : d=N-M
      · simpa [h] using Reg
      · have D : d+1 < N-M+1 := by omega
        have X : d+1∉J := fun hx=>by have:=J.le_max' _ hx;omega
        have Y : ¬p*((M:ℝ)-1)*geoPrefix r (d+1) ≤ (N-(d+1):ℕ) := fun h=>X (mem_filter.mpr ⟨mem_range.mpr D,h⟩)
        have E : ((N-d:ℕ):ℝ)-1=(N-(d+1):ℕ) := by rw [show N-(d+1)=N-d-1 by omega,Nat.cast_sub (by omega : 1 ≤ N-d),Nat.cast_one]
        have Z := lt_of_not_ge Y;rw [←E] at Z
        by_contra! V
        have W:=mul_lt_mul_of_pos_right V Hm
        nlinarith only [Z,W,T']
    rw [geoPrefix_succ] at V
    have W : 0 ≤ p*((N-d:ℕ)-M:ℝ)*r^d := by
      exact mul_nonneg (mul_nonneg P.le (sub_nonneg.mpr T')) (pow_nonneg (by linarith) _)
    nlinarith only [V,W]

#print axioms weighted_properties
#print axioms weighted_plateau_exists
end
end DecisionStoppingErasedAdvice
