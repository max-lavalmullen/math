import MathProofs.DecisionChannelCoveragePure
namespace DecisionChannelCoverage
open Finset
noncomputable section
variable {G Z : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
  [Fintype Z] [DecidableEq Z] [Nonempty Z]

def groupSupport (S : Finset G) (k x : G) : Prop := x-k∈S
instance (S : Finset G) : DecidableRel (groupSupport S) := fun k x=>inferInstanceAs (Decidable (x-k∈S))

theorem group_support_rowsum (S : Finset G) (k : G) :
    (∑ x : G,if groupSupport S k x then (1:ℝ) else 0)=S.card := by
  unfold groupSupport
  rw [show (∑ x : G,if x-k∈S then (1:ℝ) else 0)=∑ x : G,if x∈S then (1:ℝ) else 0 from
    Equiv.sum_comp (Equiv.subRight k) (fun x=>if x∈S then (1:ℝ) else 0)]
  simp

theorem pure_translate (S : Finset G) (d : Z→G) (e : G→Z) (u k : G) :
    pureMass (groupSupport S) (fun z=>d z+u) (fun x=>e (x-u)) k=pureMass (groupSupport S) d e (k-u) := by
  unfold pureMass
  have H (x : G) : (groupSupport S k x ∧ d (e (x-u))+u=k) ↔
      (groupSupport S (k-u) (x-u) ∧ d (e (x-u))=k-u) := by
    unfold groupSupport
    rw [show x-u-(k-u)=x-k by abel]
    exact and_congr_right' ⟨fun h=>eq_sub_of_add_eq h,fun h=>add_eq_of_eq_sub h⟩
  simp_rw [H]
  exact Equiv.sum_comp (Equiv.subRight u) (fun x=>if groupSupport S (k-u) x ∧ d (e x)=k-u then (1:ℝ) else 0)

theorem pure_seed_equalizes (S : Finset G) (d : Z→G) (e : G→Z) (k : G) :
    (∑ u : G,successMass (fun k x=>if groupSupport S k x then 1 else 0)
      (fun x z=>if z=e (x-u) then 1 else 0) (fun z j=>if d z+u=j then 1 else 0) k)=
      ∑ j,pureMass (groupSupport S) d e j := by
  simp_rw [pureMass_kernel,pure_translate]
  exact Equiv.sum_comp (Equiv.subLeft k) (pureMass (groupSupport S) d e)

def normalizedGain {U : Type} [Fintype U] (S : Finset G) (π : U→ℝ)
    (E : U→G→Z→ℝ) (D : U→Z→G→ℝ) (k : G) : ℝ :=
  (∑ u,π u*successMass (fun k x=>if groupSupport S k x then 1 else 0) (E u) (D u) k)/S.card

theorem group_shared_upper {U : Type} [Fintype U] (S : Finset G) (SN : S.Nonempty)
    (π : U→ℝ) (E : U→G→Z→ℝ) (D : U→Z→G→ℝ)
    (PN : ∀ u,0≤π u) (PS : ∑ u,π u=1)
    (EN : ∀ u x z,0≤E u x z) (ES : ∀ u x,∑ z,E u x z=1)
    (DN : ∀ u z k,0≤D u z k) (DS : ∀ u z,∑ k,D u z k=1)
    (c : ℕ) (C : ∀ d : Z→G,coverCount (groupSupport S) d≤c) :
    ∃ k, normalizedGain S π E D k≤(c:ℝ)/(Fintype.card G*S.card) := by
  classical
  have SC : (0:ℝ)<S.card := by exact_mod_cast card_pos.mpr SN
  have GC : (0:ℝ)<Fintype.card G := by exact_mod_cast Fintype.card_pos
  let f : G→ℝ := fun k=>∑ u,π u*successMass (fun k x=>if groupSupport S k x then 1 else 0) (E u) (D u) k
  have H : ∑ k,f k≤c := by
    unfold f
    rw [sum_comm]
    simp_rw [←mul_sum]
    calc
      _ ≤ ∑ u,π u*c := sum_le_sum fun u _=>mul_le_mul_of_nonneg_left
        (uniform_support_bound (groupSupport S) (E u) (D u) (EN u) (ES u) (DN u) (DS u) c C) (PN u)
      _ = _ := by rw [←sum_mul,PS,one_mul]
  obtain ⟨k,_,K⟩:=exists_min_image univ f univ_nonempty
  have J : f k*(Fintype.card G:ℝ)≤c := by
    calc
      _ = ∑ j : G,f k := by simp [mul_comm]
      _ ≤ _ := (sum_le_sum fun j _=>K j (mem_univ _)).trans H
  refine ⟨k,?_⟩
  unfold normalizedGain
  push_cast
  change f k/(S.card:ℝ)≤(c:ℝ)/((Fintype.card G:ℝ)*(S.card:ℝ))
  have V : f k≤(c:ℝ)/(Fintype.card G:ℝ):=(le_div_iff₀ GC).mpr J
  simpa [div_div] using div_le_div_of_nonneg_right V SC.le

theorem group_shared_achieve (S : Finset G) (SN : S.Nonempty) (d : Z→G) :
    ∃ (π : G→ℝ) (E : G→G→Z→ℝ) (D : G→Z→G→ℝ),
      (∀ u,0≤π u)∧(∑ u,π u=1)∧(∀ u x z,0≤E u x z)∧(∀ u x,∑ z,E u x z=1)∧
      (∀ u z k,0≤D u z k)∧(∀ u z,∑ k,D u z k=1)∧
      ∀ k,normalizedGain S π E D k=(coverCount (groupSupport S) d:ℝ)/(Fintype.card G*S.card) := by
  classical
  obtain ⟨e,W⟩:=pure_coverage_achieve (groupSupport S) d
  let π : G→ℝ := fun _=>1/(Fintype.card G:ℝ)
  let E : G→G→Z→ℝ := fun u x z=>if z=e (x-u) then 1 else 0
  let D : G→Z→G→ℝ := fun u z j=>if d z+u=j then 1 else 0
  have GC : (0:ℝ)<Fintype.card G := by exact_mod_cast Fintype.card_pos
  refine ⟨π,E,D,?_,?_,?_,?_,?_,?_,fun k=>?_⟩
  · intro u;positivity
  · simp [π,GC.ne']
  · intro u x z;unfold E;split <;> norm_num
  · intro u x;simp [E]
  · intro u z k;unfold D;split <;> norm_num
  · intro u z;simp [D]
  · unfold normalizedGain π E D
    rw [←mul_sum,pure_seed_equalizes,W]
    push_cast
    ring

#print axioms group_support_rowsum
#print axioms pure_translate
#print axioms pure_seed_equalizes
#print axioms group_shared_upper
#print axioms group_shared_achieve
end
end DecisionChannelCoverage
