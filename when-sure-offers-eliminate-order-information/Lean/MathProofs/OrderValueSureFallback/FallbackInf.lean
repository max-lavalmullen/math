import MathProofs.OrderValueSureFallback.FallbackRelabel
namespace Fallback
open OrderValue ManySure Finset Filter Topology Set
noncomputable section

theorem base_bounds {k : ℕ} (F : Fin k→ℝ→ℝ) (H : admissible F) :
    0≤baseRetention F ∧ baseRetention F≤1 := by
  have B:=baseHidden_ge F (fun i t _=>H.2.2 i t) Finset.univ
  have R : 1≤baseRevealed F Finset.univ:=avg_ge _ _ _ (fun L _=>seeded_delete_ge F (fun i t _=>H.2.2 i t) L)
  have J:=hidden_le_revealed F H.1 H.2.1 1 k Finset.univ (by simp)
  have J' : baseHidden F Finset.univ≤baseRevealed F Finset.univ := by simpa [baseHidden,baseRevealed] using J
  unfold baseRetention
  exact ⟨div_nonneg (by linarith) (by linarith),(div_le_iff₀ (by linarith)).2 (by simpa using J')⟩

theorem expanded_bounds {k : ℕ} (F : Fin k→ℝ→ℝ) (H : admissible F) (m : ℕ) (hm:0<k+m) :
    0≤expandedRetention F m ∧ expandedRetention F m≤1 := by
  have G:=expanded_admissible F H m
  have R:=actual_ge_one (expand F m) G.2.2 Finset.univ ⟨⟨0,hm⟩,mem_univ _⟩
  rw [avg_revealed_eq] at R
  have J:=hidden_le_revealed (expand F m) G.1 G.2.1 0 (k+m) Finset.univ (by simp)
  rw [hidden_zero] at J
  have E : avg (Finset.univ : Finset (Fin (k+m))) (seeded (expand F m) 0)=revealedOrder (expand F m) := by
    rw [←avg_revealed_eq]
    unfold avg
    congr 1
    exact sum_congr rfl fun L _=>(revealed_eq_seeded _ _).symm
  rw [E] at J
  have HNN : ∀ j (S : Finset (Fin (k+m))),0≤hiddenStage (expand F m) j S := by
    intro j S
    cases j with
    | zero=>simp [hiddenStage]
    | succ j=>rw [hiddenStage];exact div_nonneg (sum_nonneg fun i _=>(G.2.2 i _).trans' (by norm_num)) (by positivity)
  have B:0≤hiddenOrder (expand F m):=HNN _ _
  unfold expandedRetention
  exact ⟨div_nonneg B (by linarith),(div_le_iff₀ (by linarith)).2 (by simpa [hiddenOrder] using J)⟩

def baseSet {k : ℕ} (A : Set (Fin k→ℝ→ℝ)) := baseRetention '' A
def expandedSet {k : ℕ} (A : Set (Fin k→ℝ→ℝ)) (m : ℕ) := (fun F=>expandedRetention F m) '' A
def baseInf {k : ℕ} (A : Set (Fin k→ℝ→ℝ)) := sInf (baseSet A)
def expandedInf {k : ℕ} (A : Set (Fin k→ℝ→ℝ)) (m : ℕ) := sInf (expandedSet A m)

theorem base_bdd {k : ℕ} (A : Set (Fin k→ℝ→ℝ)) (h : ∀ F∈A,admissible F) :
    BddBelow (baseSet A) := by
  refine ⟨0,?_⟩
  rintro x ⟨F,hF,rfl⟩
  exact (base_bounds F (h F hF)).1

theorem expanded_bdd {k : ℕ} (A : Set (Fin k→ℝ→ℝ)) (h : ∀ F∈A,admissible F) (m : ℕ) (hm:0<k+m) :
    BddBelow (expandedSet A m) := by
  refine ⟨0,?_⟩
  rintro x ⟨F,hF,rfl⟩
  exact (expanded_bounds F (h F hF) m hm).1

theorem uniform_inf {k : ℕ} (A : Set (Fin k→ℝ→ℝ)) (h : ∀ F∈A,admissible F)
    (H:A.Nonempty) (m : ℕ) (hm:0<k+m) :
    |expandedInf A m-baseInf A|≤(k:ℝ)/((k+m:ℕ):ℝ) := by
  let e:ℝ:=(k:ℝ)/((k+m:ℕ):ℝ)
  rw [abs_le]
  constructor
  · have L : baseInf A-e≤expandedInf A m := by
      unfold expandedInf
      apply le_csInf (H.image _)
      rintro x ⟨F,hF,rfl⟩
      have K:=abs_le.mp (expanded_uniform F (h F hF) m hm)
      have V:=csInf_le (base_bdd A h) (show baseRetention F∈baseSet A from ⟨F,hF,rfl⟩)
      change baseInf A≤_ at V
      linarith only [K.1,V]
    change -e≤_
    linarith
  · have L : expandedInf A m-e≤baseInf A := by
      unfold baseInf
      apply le_csInf (H.image _)
      rintro x ⟨F,hF,rfl⟩
      have K:=abs_le.mp (expanded_uniform F (h F hF) m hm)
      have V:=csInf_le (expanded_bdd A h m hm) (show expandedRetention F m∈expandedSet A m from ⟨F,hF,rfl⟩)
      change expandedInf A m≤_ at V
      linarith only [K.2,V]
    change _≤e
    linarith

theorem inf_limit {k : ℕ} (A : Set (Fin k→ℝ→ℝ)) (h : ∀ F∈A,admissible F) (H:A.Nonempty) :
    Tendsto (expandedInf A) atTop (𝓝 (baseInf A)) := by
  have C : Tendsto (fun m:ℕ=>((k+m:ℕ):ℝ)) atTop atTop := by
    apply tendsto_atTop_mono' _ _ (tendsto_natCast_atTop_atTop : Tendsto (fun m:ℕ=>(m:ℝ)) atTop atTop)
    exact Eventually.of_forall (fun m=>by push_cast;linarith [show 0≤(k:ℝ) by positivity])
  have J:=tendsto_inv_atTop_zero.comp C
  have K : Tendsto (fun m:ℕ=>(k:ℝ)/((k+m:ℕ):ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_const_nhds.mul J : Tendsto (fun m:ℕ=>(k:ℝ)*((k+m:ℕ):ℝ)⁻¹) atTop (𝓝 ((k:ℝ)*0)))
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [(tendsto_order.1 K).2 ε he,eventually_ge_atTop (1:ℕ)] with m j hm
  rw [Real.dist_eq]
  exact (uniform_inf A h H m (by omega)).trans_lt j

theorem baseInf_small {k : ℕ} (A : Set (Fin k→ℝ→ℝ)) (h : ∀ F∈A,admissible F) (H:A.Nonempty) (hk:k≤2) :
    baseInf A=1 := by
  have J : baseSet A={1} := by
    ext x
    constructor
    · rintro ⟨F,hF,rfl⟩
      have K:=small_equal F Finset.univ (by simpa using hk)
      have R : 1≤baseRevealed F Finset.univ:=avg_ge _ _ _ (fun L _=>seeded_delete_ge F (fun i t _=>(h F hF).2.2 i t) L)
      unfold baseRetention
      rw [K,div_self (by linarith)]
      exact mem_singleton _
    · intro hx
      obtain ⟨F,hF⟩:=H
      have K:=small_equal F Finset.univ (by simpa using hk)
      have R : 1≤baseRevealed F Finset.univ:=avg_ge _ _ _ (fun L _=>seeded_delete_ge F (fun i t _=>(h F hF).2.2 i t) L)
      refine ⟨F,hF,?_⟩
      rw [Set.mem_singleton_iff.mp hx]
      unfold baseRetention
      rw [K,div_self (by linarith)]
  unfold baseInf
  rw [J,csInf_singleton]

#print axioms inf_limit
#print axioms baseInf_small
end
end Fallback
