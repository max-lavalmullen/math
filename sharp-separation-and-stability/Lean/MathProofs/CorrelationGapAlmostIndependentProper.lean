import MathProofs.CorrelationGapFiniteLowMassWitness

namespace MathProofs.CorrelationGapAlmostIndependent
open scoped BigOperators
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

def siteMass (x : I → ℝ) (A : Finset I) : ℝ := ∑ i∈A,x i

def independentHit (x : I → ℝ) (A : Finset I) : ℝ := 1-∏ i∈A,(1-x i)

def scalarRetention (m h : ℝ) : ℝ := if m=0 then 1 else h/m

def independentRetention (x : I → ℝ) (A : Finset I) : ℝ :=
  scalarRetention (siteMass x A) (independentHit x A)

private theorem independent_hit_nneg {x : I → ℝ} (hx : ∀ i, 0≤x i ∧ x i≤1)
    (A : Finset I) :
    0≤independentHit x A := by
  unfold independentHit
  apply sub_nonneg.mpr
  exact Finset.prod_le_one (fun i _ => sub_nonneg.mpr (hx i).2)
    (fun i _ => sub_le_self _ (hx i).1)

theorem zero_mass_zero_hit {x : I → ℝ} (hx : ∀ i,0≤x i)
    {A : Finset I} (h : siteMass x A=0) :
    independentHit x A=0 := by
  have hx0 (i : I) (hi : i∈A) : x i=0 := by
    apply le_antisymm _ (hx i)
    have z := Finset.single_le_sum (f:=x) (fun j _ => hx j) hi
    change x i≤siteMass x A at z
    simpa only [h] using z
  unfold independentHit
  have ep : ∏ i∈A,(1-x i)=1 := by
    apply Finset.prod_eq_one
    exact fun i hi=>by rw [hx0 i hi,sub_zero]
  rw [ep,sub_self]

private theorem append_anti {m h u v : ℝ} (m0 : 0≤m)
    (hm0 : m=0 → h=0) (hle : m*(1-h)≤h)
    (hu : 0≤u) (huv : u≤v) :
    scalarRetention (m+v) (h+(1-h)*v) ≤ scalarRetention (m+u) (h+(1-h)*u) := by
  by_cases hm : m=0
  · rw [hm, hm0 hm, zero_add, zero_add]
    simp only [sub_zero, one_mul]
    have ee (a : ℝ) : scalarRetention a a=1 := by
      by_cases e : a=0
      · simp [scalarRetention,e]
      · simp [scalarRetention,e,div_self e]
    rw [ee,ee]
  · have mp : 0<m := lt_of_le_of_ne m0 (Ne.symm hm)
    have dp : 0<m+u := add_pos_of_pos_of_nonneg mp hu
    have dq : 0<m+v := add_pos_of_pos_of_nonneg mp (hu.trans huv)
    unfold scalarRetention
    rw [if_neg dq.ne', if_neg dp.ne', div_le_div_iff₀ dq dp]
    have h := mul_nonneg (sub_nonneg.mpr huv) (sub_nonneg.mpr hle)
    nlinarith only [h]

theorem independentRetention_insert_replace {x : I → ℝ} (hx : ∀ i,0≤x i ∧ x i≤1)
    (A : Finset I) {i j : I} (hi : i∉A) (hj : j∉A) (hij : x i≤x j) :
    independentRetention x (insert j A) ≤ independentRetention x (insert i A) := by
  let m := siteMass x A
  let h := independentHit x A
  have m0 : 0≤m := Finset.sum_nonneg (fun i _ => (hx i).1)
  have hm0 (he : m=0) : h=0 := zero_mass_zero_hit (fun l => (hx l).1) he
  have hh := MathProofs.CorrelationGapFinite.product_failure_times_one_add_sum x hx A
  have hle : m*(1-h)≤h := by
    change (∏ i∈A,(1-x i))*(1+m)≤1 at hh
    dsimp only [h, independentHit]
    nlinarith only [hh]
  have B (l : I) (hl : l∉A) : independentRetention x (insert l A) =
      scalarRetention (m+x l) (h+(1-h)*x l) := by
    unfold independentRetention siteMass independentHit
    rw [Finset.sum_insert hl,Finset.prod_insert hl]
    congr 1
    · change x l+m=m+x l
      ring
    · change 1-(1-x l)*(∏ i∈A,(1-x i))=h+(1-h)*x l
      unfold h independentHit
      ring
  rw [B i hi,B j hj]
  exact append_anti m0 hm0 hle (hx i).1 hij

theorem independentRetention_insert_le {x : I → ℝ} (hx : ∀ i,0≤x i ∧ x i≤1)
    (A : Finset I) (j : I) :
    independentRetention x (insert j A) ≤ independentRetention x A := by
  by_cases hj : j∈A
  · rw [Finset.insert_eq_of_mem hj]
  let m := siteMass x A
  let h := independentHit x A
  have m0 : 0≤m := Finset.sum_nonneg (fun i _ => (hx i).1)
  have hm0 (he : m=0) : h=0 := zero_mass_zero_hit (fun l => (hx l).1) he
  have hh := MathProofs.CorrelationGapFinite.product_failure_times_one_add_sum x hx A
  have hle : m*(1-h)≤h := by
    change (∏ i∈A,(1-x i))*(1+m)≤1 at hh
    dsimp only [h, independentHit]
    nlinarith only [hh]
  have B : independentRetention x (insert j A) =
      scalarRetention (m+x j) (h+(1-h)*x j) := by
    unfold independentRetention siteMass independentHit
    rw [Finset.sum_insert hj,Finset.prod_insert hj]
    congr 1
    · change x j+m=m+x j
      ring
    · change 1-(1-x j)*(∏ i∈A,(1-x i))=h+(1-h)*x j
      unfold h independentHit
      ring
  rw [B]
  exact (append_anti m0 hm0 hle (u:=0) (v:=x j) le_rfl (hx j).1).trans_eq (by
    change scalarRetention (m+0) (h+(1-h)*0)=scalarRetention m h
    simp)

theorem independentRetention_antitone {x : I → ℝ} (hx : ∀ i,0≤x i ∧ x i≤1)
    {A B : Finset I} (h : A ⊆ B) : independentRetention x B ≤ independentRetention x A := by
  classical
  suffices h' : ∀ C : Finset I, independentRetention x (A ∪ C) ≤ independentRetention x A by
    simpa [Finset.union_eq_right.mpr h] using h' B
  intro C
  induction C using Finset.induction_on with
  | empty => simp
  | @insert j C hj ih =>
    rw [Finset.union_insert]
    exact (independentRetention_insert_le hx _ _).trans ih

/-- Among proper subsets, delete a smallest marginal to obtain the
least independent retention. A zero-mass subset has conventionally
retention one and does not affect the minimum. -/
theorem proper_retention_minimum {x : I → ℝ} (hx : ∀ i,0≤x i ∧ x i≤1)
    (k : I) (hk : ∀ i, x k≤x i)
    {A : Finset I} (hA : A ≠ Finset.univ) :
    independentRetention x (Finset.univ.erase k) ≤ independentRetention x A := by
  classical
  by_cases hm : k ∈ A
  · obtain ⟨j,hj⟩ : ∃ j : I, j ∉ A := by
      by_contra h
      push_neg at h
      exact hA (Finset.eq_univ_of_forall h)
    have hke : k ∉ A.erase k := Finset.notMem_erase _ _
    have hje : j ∉ A.erase k := fun h => hj (Finset.mem_of_mem_erase h)
    have rel : insert j (A.erase k) ⊆ Finset.univ.erase k := by
      intro i hi
      refine Finset.mem_erase.mpr ⟨?_,Finset.mem_univ _⟩
      rcases Finset.mem_insert.mp hi with rfl | h
      · exact fun e => hj (e ▸ hm)
      · exact (Finset.mem_erase.mp h).1
    calc
      _ ≤ independentRetention x (insert j (A.erase k)) := independentRetention_antitone hx rel
      _ ≤ independentRetention x (insert k (A.erase k)) :=
        independentRetention_insert_replace hx _ hke hje (hk j)
      _ = _ := by rw [Finset.insert_erase hm]
  · apply independentRetention_antitone hx
    intro i hi
    exact Finset.mem_erase.mpr ⟨fun e => hm (e ▸ hi),Finset.mem_univ _⟩

end

#print axioms independentRetention_antitone
#print axioms proper_retention_minimum
end MathProofs.CorrelationGapAlmostIndependent
