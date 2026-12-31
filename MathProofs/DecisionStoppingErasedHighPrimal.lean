import MathProofs.DecisionStoppingErasedMarked
import MathProofs.DecisionStoppingErasedWeightedPlateau
namespace DecisionStoppingErasedAdvice
open Finset DecisionStoppingAdvice
noncomputable section
variable {q d m : ℕ}

theorem weighted_inclusion_algebra (p g z M t : ℝ)
    (P : 0 < p) (PU : p ≤ 1) (G : 0 ≤ g) (GP : g ≤ p)
    (Z : 0 ≤ z) (ZG : z ≤ g) (Z1 : z < 1) (T : 1 < t) (E : t*g=p*(M-1)+z) :
    let f := (g-z)/(p*(1-z))
    0 ≤ f ∧ f ≤ 1 ∧ z+p*(1-z)*f=g ∧
    p*(z*((M-1)/(t-1))+(1-z)*((M-1-f)/(t-1)))=g := by
  dsimp
  have D : 0 < p*(1-z) := mul_pos P (by linarith)
  have Q : 0 < t-1 := by linarith
  refine ⟨div_nonneg (sub_nonneg.mpr ZG) D.le,?_,?_,?_⟩
  · apply (div_le_iff₀ D).2
    nlinarith [mul_nonneg (sub_nonneg.mpr PU) Z]
  · field_simp
  · have X : p*(1-z)*((g-z)/(p*(1-z)))=g-z := by field_simp
    calc
      _ = (p*(M-1)-p*(1-z)*((g-z)/(p*(1-z))))/(t-1) := by ring
      _ = g := by rw [X];apply (div_eq_iff Q.ne').2;linarith

theorem weighted_seed_equalizer (r p g z : ℝ) (R : 1 ≤ r) (P : 0 < p) (PU : p ≤ 1)
    (G : 0 ≤ g) (GP : g ≤ p) (Z : 0 ≤ z) (ZG : z ≤ g) (Z1 : z < 1)
    (H : m ≤ q) (M : 0 < m)
    (E : ((q+1:ℕ):ℝ)*g=p*m+z)
    (F : r^d*z+geoPrefix r d*g=1) :
    let f := (g-z)/(p*(1-z))
    let W : Fin (d+1)→ℝ := fun i=>maxWeight r g z i.val
    let π : PlateauSeed q d→ℝ := seedWeight W f
    (∀ u,0 ≤ π u)∧(∑ u,π u=1)∧
    ∀ k : Fin (q+d+1),p*bookInclusion π (seedDecoder H M) k+(1-p)*bookMark π (seedDecoder H M) k-(r-1)*bookEarly π (seedDecoder H M) k=g := by
  dsimp only
  let f := (g-z)/(p*(1-z))
  let W : Fin (d+1)→ℝ := fun i=>maxWeight r g z i.val
  let π : PlateauSeed q d→ℝ := seedWeight W f
  change (∀ u,0 ≤ π u)∧(∑ u,π u=1)∧∀ k,p*bookInclusion π (seedDecoder H M) k+(1-p)*bookMark π (seedDecoder H M) k-(r-1)*bookEarly π (seedDecoder H M) k=g
  have T : 1 < ((q+1:ℕ):ℝ) := by exact_mod_cast (show 1 < q+1 by omega)
  obtain ⟨FN,FU,Sp,Se⟩ := weighted_inclusion_algebra p g z ((m+1:ℕ):ℝ) ((q+1:ℕ):ℝ) P PU G GP Z ZG Z1 T (by convert E using 1 <;> push_cast <;> ring)
  have WS : ∑ i,W i=1 := by
    rw [Fin.sum_univ_eq_sum_range (fun i=>maxWeight r g z i),maxWeight_sum,maxCum]
    linarith only [F]
  refine ⟨seedWeight_nonneg W (fun i=>maxWeight_nonneg r g z R G Z i.val) f FN FU,seed_sum W WS f,fun k=>?_⟩
  have W0 : W 0=z := rfl
  by_cases h : k.val < q
  · let a : Fin q := ⟨k.val,h⟩
    have K : k=earlyEmbed q d a := Fin.ext rfl
    rw [K,early_inclusion H M W WS f,early_mark_zero H M W f,early_early H M W f,W0,mul_zero,mul_zero,add_zero,sub_zero]
    simpa [f,mul_div_assoc] using Se
  · let l : Fin (d+1) := ⟨k.val-q,by omega⟩
    have K : k=topDate q l := by apply Fin.ext;change k.val=q+(k.val-q);omega
    rw [K,top_inclusion H M W WS f,top_mark H M W f,top_early H M W f]
    by_cases hl : l=0
    · rw [hl]
      simp [W0]
      change p*(z+(1-z)*f)+(1-p)*z=g
      have V : z+p*(1-z)*f=g := Sp
      linarith only [V]
    · rw [if_neg hl]
      have J : p*W l+(1-p)*W l=W l := by ring
      rw [J]
      change maxWeight r g z l.val-(r-1)*(∑ i : Fin (d+1),if i < l then maxWeight r g z i.val else 0)=g
      rw [maxWeight_prefix]
      obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (show l.val≠0 from fun h=>hl (Fin.ext h))
      rw [hj];exact maxWeight_equalizer r g z j

theorem weighted_primal (r p g z : ℝ) (R : 1 ≤ r) (P : 0 < p) (PU : p ≤ 1)
    (G : 0 ≤ g) (GP : g ≤ p) (Z : 0 ≤ z) (ZG : z ≤ g) (Z1 : z < 1)
    (H : m ≤ q) (M : 0 < m)
    (E : ((q+1:ℕ):ℝ)*g=p*m+z) (F : r^d*z+geoPrefix r d*g=1) :
    ∃ (π : PlateauSeed q d→ℝ)
      (A : PlateauSeed q d→Fin (q+d+1)→Fin (m+1)→ℝ)
      (B : PlateauSeed q d→Fin (m+1)→ℝ) (D : PlateauSeed q d→Fin (m+1)→Fin (q+d+1)→ℝ),
      (∀ u,0 ≤ π u)∧(∑ u,π u=1)∧(∀ u k z,0 ≤ A u k z)∧(∀ u k,∑ z,A u k z=1)∧
      (∀ u z,0 ≤ B u z)∧(∀ u,∑ z,B u z=1)∧(∀ u z k,0 ≤ D u z k)∧(∀ u z,∑ k,D u z k=1)∧
      ∀ k,(∑ u,π u*noisyRisk r 1 p (A u) (B u) (D u) k)=1-g := by
  obtain ⟨PN,PS,K⟩ := weighted_seed_equalizer r p g z R P PU G GP Z ZG Z1 H M E F
  obtain ⟨A,B,D,AN,AS,BN,BS,DN,DS,S⟩ := marked_book_implements r p _ PS (seedDecoder H M)
  refine ⟨_,A,B,D,PN,PS,AN,AS,BN,BS,DN,DS,fun k=>?_⟩
  rw [S];linarith only [K k]

#print axioms weighted_inclusion_algebra
#print axioms weighted_seed_equalizer
#print axioms weighted_primal
end
end DecisionStoppingErasedAdvice
