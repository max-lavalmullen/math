import MathProofs.DecisionStoppingGeometricDateGame
namespace DecisionStoppingAdvice
open Finset DecisionStoppingPathwiseTransfer
noncomputable section

def geoPrefix (r : ℝ) (d : ℕ) := ∑ i ∈ range d,r^i

theorem geoPrefix_succ (r : ℝ) (d : ℕ) :
    geoPrefix r (d+1)=geoPrefix r d+r^d := by simp [geoPrefix,sum_range_succ]

theorem geoPrefix_nonneg (r : ℝ) (R : 0 ≤ r) (d : ℕ) : 0 ≤ geoPrefix r d :=
  sum_nonneg fun i _=>pow_nonneg R i

theorem geoPrefix_succ_ge_one (r : ℝ) (R : 0 ≤ r) (d : ℕ) :
    1 ≤ geoPrefix r (d+1) := by
  simpa [geoPrefix] using single_le_sum (f:=fun i=>r^i) (fun i _=>pow_nonneg R i)
    (show 0∈range (d+1) by simp)

def plateauGain (r : ℝ) (M t d : ℕ) : ℝ :=
  (((M:ℝ)-1)*r^d+1)/((t:ℝ)*r^d+geoPrefix r d)

def plateauFirst (r : ℝ) (M t d : ℕ) := (t:ℝ)*plateauGain r M t d-((M:ℝ)-1)

theorem plateau_gain_properties (r : ℝ) (R : 1 ≤ r) (M t d : ℕ) (M0 : 0 < M)
    (Mt : M ≤ t) :
    0 < plateauGain r M t d ∧ plateauGain r M t d ≤ 1 ∧
    (0 ≤ plateauFirst r M t d ↔ ((M:ℝ)-1)*geoPrefix r d ≤ t) ∧
    (plateauFirst r M t d ≤ plateauGain r M t d ↔
      (t:ℝ)-1 ≤ ((M:ℝ)-1)*geoPrefix r (d+1)) ∧
    r^d*plateauFirst r M t d+geoPrefix r d*plateauGain r M t d=1 := by
  have RP : 0 < r := by linarith
  have P : 0 < r^d := pow_pos RP _
  have O : 1 ≤ r^d := one_le_pow₀ R
  have T : 0 < (t:ℝ) := by exact_mod_cast (lt_of_lt_of_le M0 Mt)
  have N : 0 ≤ geoPrefix r d := geoPrefix_nonneg r RP.le d
  have H : 0 ≤ (M:ℝ)-1 := by
    have Hn : (1:ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
    linarith
  have D : 0 < (t:ℝ)*r^d+geoPrefix r d := by positivity
  have U : 0 < ((M:ℝ)-1)*r^d+1 := by positivity
  have Mle : (M:ℝ) ≤ t := by exact_mod_cast Mt
  have A : 0 < plateauGain r M t d := div_pos U D
  have B : plateauGain r M t d ≤ 1 := by
    unfold plateauGain
    apply (div_le_iff₀ D).2
    nlinarith [mul_nonneg (sub_nonneg.mpr Mle) P.le]
  refine ⟨A,B,?_,?_,?_⟩
  · have E : plateauFirst r M t d =
        ((t:ℝ)-((M:ℝ)-1)*geoPrefix r d)/((t:ℝ)*r^d+geoPrefix r d) := by
        unfold plateauFirst plateauGain;field_simp;ring
    rw [E,le_div_iff₀ D,zero_mul,sub_nonneg]
  · have E : plateauFirst r M t d-plateauGain r M t d =
          ((t:ℝ)-1-((M:ℝ)-1)*geoPrefix r (d+1))/((t:ℝ)*r^d+geoPrefix r d) := by
        unfold plateauFirst plateauGain;rw [geoPrefix_succ];field_simp;ring
    rw [←sub_nonpos,E,div_le_iff₀ D,zero_mul,sub_nonpos]
  · unfold plateauFirst plateauGain
    field_simp
    ring

/-- The last d whose plateau is feasible automatically also has the
upper inequality. This includes r=1 and M=1, without numerical search. -/
theorem plateau_exists (r : ℝ) (R : 1 ≤ r) (N M : ℕ) (M0 : 0 < M) (MN : M ≤ N) :
    ∃ d : ℕ, d ≤ N-M ∧ 0 ≤ plateauFirst r M (N-d) d ∧
      plateauFirst r M (N-d) d ≤ plateauGain r M (N-d) d := by
  classical
  let J := (range (N-M+1)).filter (fun d=>((M:ℝ)-1)*geoPrefix r d≤(N-d:ℕ))
  have JN : J.Nonempty := ⟨0,by simp [J,geoPrefix]⟩
  let d := J.max' JN
  have Hd : d∈J := J.max'_mem JN
  have H1 : d≤N-M := by have := mem_range.mp (mem_filter.mp Hd).1;omega
  have H2 : ((M:ℝ)-1)*geoPrefix r d≤(N-d:ℕ) := (mem_filter.mp Hd).2
  have T : M≤N-d := by omega
  obtain ⟨_,_,F,G,_⟩ := plateau_gain_properties r R M (N-d) d M0 T
  refine ⟨d,H1,F.mpr H2,G.mpr ?_⟩
  by_cases h : d=N-M
  · have E : N-d=M := by omega
    rw [E]
    have A : 0≤(M:ℝ)-1 := by
      have Hn : (1:ℝ)≤M := by exact_mod_cast (show 1 ≤ M by omega)
      linarith
    simpa using mul_le_mul_of_nonneg_left (geoPrefix_succ_ge_one r (by linarith) d) A
  · have D : d+1 < N-M+1 := by omega
    have X : d+1∉J := fun hx=>by have := J.le_max' _ hx;omega
    have Y : ¬((M:ℝ)-1)*geoPrefix r (d+1)≤(N-(d+1):ℕ) := by
      intro HY;exact X (mem_filter.mpr ⟨mem_range.mpr D,HY⟩)
    have ZZ : ((N-d:ℕ):ℝ)-1 = (N-(d+1):ℕ) := by
      rw [Nat.cast_sub (by omega : d+1≤N),Nat.cast_add,Nat.cast_one,Nat.cast_sub (by omega : d≤N)]
      ring
    rw [ZZ]
    exact (lt_of_not_ge Y).le

#print axioms plateau_gain_properties
#print axioms plateau_exists
end
end DecisionStoppingAdvice
