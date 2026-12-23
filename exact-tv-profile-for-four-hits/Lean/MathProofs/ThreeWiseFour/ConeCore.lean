import Mathlib

namespace MathProofs.ThreeWiseFour.Cone

noncomputable section
open scoped BigOperators
set_option linter.unusedSectionVars false

variable {I J V : Type*} [Fintype I] [Fintype J] [AddCommGroup V] [Module ℝ V]

def InConicSpan (v : I → V) (x : V) : Prop :=
  ∃ a : I → ℝ, (∀ i,0≤a i) ∧ x=∑ i, a i • v i

theorem gen_zero (w : J → V) : InConicSpan w 0 := by
  refine ⟨fun _ => 0,by simp,by simp⟩

theorem gen_add (w : J → V) {x y : V} (hx : InConicSpan w x)
    (hy : InConicSpan w y) : InConicSpan w (x+y) := by
  obtain ⟨a,ha,rfl⟩ := hx
  obtain ⟨b,hb,rfl⟩ := hy
  exact ⟨fun j => a j+b j,fun j => add_nonneg (ha j) (hb j),by simp [add_smul,Finset.sum_add_distrib]⟩

theorem gen_smul (w : J → V) {x : V} {t : ℝ} (ht : 0≤t)
    (hx : InConicSpan w x) : InConicSpan w (t•x) := by
  obtain ⟨a,ha,rfl⟩ := hx
  exact ⟨fun j => t*a j,fun j => mul_nonneg ht (ha j),by simp [Finset.smul_sum,mul_smul]⟩

theorem gen_sum {α : Type*} (w : J → V) (U : Finset α) (x : α → V)
    (h : ∀ i∈U, InConicSpan w (x i)) : InConicSpan w (∑ i∈U, x i) := by
  classical
  induction U using Finset.induction_on with
  | empty => simpa using gen_zero w
  | @insert i U hi ih =>
    rw [Finset.sum_insert hi]
    exact gen_add w (h i (Finset.mem_insert_self _ _)) (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem signed_partition {G : Type*} [AddCommMonoid G] (s : I → ℝ) (f : I → G)
    (P N Z : Finset I) (hP : P = Finset.univ.filter (fun i => 0<s i))
    (hN : N = Finset.univ.filter (fun i => s i<0))
    (hZ : Z = Finset.univ.filter (fun i => s i=0)) :
    (∑ i, f i) = (∑ i∈P, f i)+(∑ i∈N, f i)+(∑ i∈Z, f i) := by
  classical
  have hNF : ((Finset.univ : Finset I).filter (fun i => ¬0<s i)).filter (fun i => s i<0) = N := by
    ext i
    simp only [hN,Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨fun h => h.2,fun h => ⟨not_lt_of_gt h,h⟩⟩
  have hZF : ((Finset.univ : Finset I).filter (fun i => ¬0<s i)).filter (fun i => ¬s i<0) = Z := by
    ext i
    simp only [hZ,Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨fun h => le_antisymm (le_of_not_gt h.1) (le_of_not_gt h.2),
      fun h => by simp [h]⟩
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset I) (fun i => 0<s i) f]
  rw [← Finset.sum_filter_add_sum_filter_not ((Finset.univ : Finset I).filter (fun i => ¬0<s i))
    (fun i => s i<0) f,hNF,hZF,← hP,add_assoc]

/-- One double-description cut with completeness based on all positive-negative
crossings, not on an adjacency heuristic. The verifier may use any explicit
retained-ray nonnegative combination for a non-adjacent crossing. -/
theorem dd_cut_complete (v : I → V) (w : J → V) (L : V →ₗ[ℝ] ℝ)
    (hs : ∀ i, 0≤L (v i) → InConicSpan w (v i))
    (hc : ∀ i j, 0<L (v i) → L (v j)<0 →
      InConicSpan w ((L (v i))•v j-(L (v j))•v i))
    {x : V} (hx : InConicSpan v x) (hl : 0≤L x) : InConicSpan w x := by
  classical
  obtain ⟨a,ha,rfl⟩ := hx
  let P : Finset I := Finset.univ.filter (fun i => 0<L (v i))
  let N : Finset I := Finset.univ.filter (fun i => L (v i)<0)
  let Z : Finset I := Finset.univ.filter (fun i => L (v i)=0)
  have pP (i : I) (hi : i∈P) : 0<L (v i) := by simpa [P] using hi
  have pN (i : I) (hi : i∈N) : L (v i)<0 := by simpa [N] using hi
  have pZ (i : I) (hi : i∈Z) : L (v i)=0 := by simpa [Z] using hi
  let xp := ∑ i∈P, a i • v i
  let xn := ∑ i∈N, a i • v i
  let xz := ∑ i∈Z, a i • v i
  have hsplit : (∑ i, a i • v i)=xp+xn+xz :=
    signed_partition (fun i => L (v i)) (fun i => a i • v i) P N Z rfl rfl rfl
  have hxp : InConicSpan w xp := gen_sum w P _ (fun i hi => gen_smul w (ha i) (hs i (pP i hi).le))
  have hxz : InConicSpan w xz := gen_sum w Z _ (fun i hi => gen_smul w (ha i) (hs i (pZ i hi).ge))
  let p := L xp
  let n := -(L xn)
  have hPsum : p = ∑ i∈P, a i * L (v i) := by simp [p,xp,map_sum,smul_eq_mul]
  have hNsum : -n = ∑ i∈N, a i * L (v i) := by simp [n,xn,map_sum,smul_eq_mul]
  have hp : 0≤p := by rw [hPsum]; exact Finset.sum_nonneg (fun i hi => mul_nonneg (ha i) (pP i hi).le)
  have hn : 0≤n := by
    have hh : ∑ i∈N, a i * L (v i) ≤ 0 := Finset.sum_nonpos (fun i hi =>
      mul_nonpos_of_nonneg_of_nonpos (ha i) (pN i hi).le)
    linarith only [hNsum,hh]
  have hLz : L xz=0 := by
    simp only [xz,map_sum,map_smul,smul_eq_mul]
    exact Finset.sum_eq_zero (fun i hi => by simp [pZ i hi])
  have hbal : n≤p := by
    rw [hsplit,map_add,map_add,hLz,add_zero] at hl
    dsimp only [p,n]
    linarith only [hl]
  by_cases hpz : p=0
  · have hnz : n=0 := le_antisymm (hpz ▸ hbal) hn
    have he : ∑ i∈N, a i * -L (v i) = 0 := by
      simp only [mul_neg,Finset.sum_neg_distrib]
      rw [← hNsum,hnz,neg_zero,neg_zero]
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i hi =>
      mul_nonneg (ha i) (neg_nonneg.mpr (pN i hi).le))).mp he
    have hxn : xn=0 := Finset.sum_eq_zero (fun i hi => by
      have hi' := (mul_eq_zero.mp (hz i hi)).resolve_right (ne_of_gt (neg_pos.mpr (pN i hi)))
      simp [hi'])
    rw [hsplit,hxn,add_zero]
    exact gen_add w hxp hxz
  · have hpp : 0<p := lt_of_le_of_ne hp (Ne.symm hpz)
    let u := p⁻¹ • xp
    let q (j : I) := v j-(L (v j))•u
    have hQ (j : I) (hj : j∈N) : InConicSpan w (q j) := by
      have haux := gen_sum w P (fun i =>
          (a i/p) • ((L (v i))•v j-(L (v j))•v i))
        (fun i hi => gen_smul w (div_nonneg (ha i) hp) (hc i j (pP i hi) (pN j hj)))
      have hOne : (∑ i∈P, (a i/p)*L (v i))=1 := by
        have hh : (∑ i∈P, (a i/p)*L (v i))=(∑ i∈P, a i*L (v i))/p := by
          simp only [div_eq_mul_inv,Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro i _
          ring
        rw [hh,← hPsum,div_self hpz]
      have hTwo : (∑ i∈P, ((a i/p)*L (v j))•v i) = (L (v j))•u := by
        simp only [u,xp,Finset.smul_sum,smul_smul]
        apply Finset.sum_congr rfl
        intro i _
        congr 1
        simp only [div_eq_mul_inv]
        ring
      have he : (∑ i∈P, (a i/p) • ((L (v i))•v j-(L (v j))•v i)) = q j := by
        simp only [smul_sub,smul_smul,Finset.sum_sub_distrib,← Finset.sum_smul,hOne,one_smul,hTwo,q]
      rwa [he] at haux
    let z := ∑ j∈N, a j•q j
    have hz : InConicSpan w z := gen_sum w N _ (fun j hj => gen_smul w (ha j) (hQ j hj))
    have hZeq : z=xn+(n/p)•xp := by
      simp only [z,q,smul_sub,smul_smul,Finset.sum_sub_distrib,← Finset.sum_smul,u,div_eq_mul_inv,xn]
      simp only [← mul_assoc,← Finset.sum_mul,← hNsum,neg_mul,neg_smul,sub_neg_eq_add]
    have hcoef : 0≤1-n/p := sub_nonneg.mpr ((div_le_one hpp).2 hbal)
    have hTotal : InConicSpan w ((1-n/p)•xp+z+xz) :=
      gen_add w (gen_add w (gen_smul w hcoef hxp) hz) hxz
    have heq : (1-n/p)•xp+z+xz = xp+xn+xz := by
      rw [hZeq,← add_assoc,add_right_comm ((1-n/p)•xp) xn ((n/p)•xp),← add_smul,
        sub_add_cancel,one_smul]
    rw [hsplit, ← heq]
    exact hTotal

#print axioms dd_cut_complete

variable {K : Type*} [Fintype K]

def rv (x : K → ℤ) : K → ℝ := fun i => (x i : ℝ)

def zscore (r x : K → ℤ) : ℤ := ∑ i, r i * x i

def rowLin (r : K → ℤ) : (K → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ i, (r i : ℝ) * x i
  map_add' x y := by simp [Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' a x := by
    simp only [Pi.smul_apply,smul_eq_mul,Finset.mul_sum,RingHom.id_apply]
    apply Finset.sum_congr rfl
    intro i _
    ring

theorem rowLin_rv (r x : K → ℤ) : rowLin r (rv x) = (zscore r x : ℝ) := by
  change (∑ i, (r i : ℝ)*(x i : ℝ)) = ((∑ i, r i*x i : ℤ) : ℝ)
  simp

structure IntConicWitness (m : ℕ) where
  den : ℤ
  coef : Fin m → ℤ

def IntConicValid {m : ℕ} (w : Fin m → K → ℤ) (x : K → ℤ) (p : IntConicWitness m) : Prop :=
  0 < p.den ∧ (∀ j,0≤p.coef j) ∧ (∀ i, p.den * x i = ∑ j, p.coef j * w j i)

instance {m : ℕ} (w : Fin m → K → ℤ) (x : K → ℤ) (p : IntConicWitness m) :
    Decidable (IntConicValid w x p) := by unfold IntConicValid; infer_instance

theorem int_conic_sound {m : ℕ} (w : Fin m → K → ℤ) (x : K → ℤ) (p : IntConicWitness m)
    (h : IntConicValid w x p) : InConicSpan (fun j => rv (w j)) (rv x) := by
  obtain ⟨hd, hc, he⟩ := h
  have hd' : 0 < (p.den : ℝ) := by exact_mod_cast hd
  refine ⟨fun j => (p.coef j : ℝ)/(p.den : ℝ),
    fun j => div_nonneg (by exact_mod_cast hc j) hd'.le,?_⟩
  funext i
  have hei : (p.den : ℝ)*(x i : ℝ) = ∑ j, (p.coef j : ℝ)*(w j i : ℝ) := by
    exact_mod_cast he i
  simp only [rv,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  calc
    (x i : ℝ) = (∑ j, (p.coef j : ℝ)*(w j i : ℝ))/(p.den : ℝ) := by
      rw [← hei]
      field_simp [ne_of_gt hd']
    _ = ∑ j, ((p.coef j : ℝ)/(p.den : ℝ))*(w j i : ℝ) := by
      simp only [div_eq_mul_inv,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      ring

def zcross (r xp xn : K → ℤ) : K → ℤ := fun i =>
  (zscore r xp) * xn i - (zscore r xn) * xp i

theorem cast_cross (r xp xn : K → ℤ) :
    rv (zcross r xp xn) = rowLin r (rv xp) • rv xn - rowLin r (rv xn) • rv xp := by
  funext i
  simp [rv,zcross,rowLin_rv,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]

theorem int_cut_sound {a b : ℕ} (v : Fin a → K → ℤ) (w : Fin b → K → ℤ) (r : K → ℤ)
    (surv : ∀ i, 0 ≤ zscore r (v i) → ∃ j, ∀ k, w j k=v i k)
    (cross : ∀ i j, 0 < zscore r (v i) → zscore r (v j) < 0 →
      ∃ p : IntConicWitness b, IntConicValid w (zcross r (v i) (v j)) p)
    (x : K → ℝ) (hx : InConicSpan (fun i => rv (v i)) x) (hl : 0≤rowLin r x) :
    InConicSpan (fun j => rv (w j)) x := by
  apply dd_cut_complete (fun i => rv (v i)) (fun j => rv (w j)) (rowLin r) _ _ hx hl
  · intro i hi
    rw [rowLin_rv] at hi
    obtain ⟨j,hj⟩ := surv i (by exact_mod_cast hi)
    have hh : v i=w j := (funext hj).symm
    change InConicSpan (fun j => rv (w j)) (rv (v i))
    rw [hh]
    classical
    refine ⟨fun k => if k=j then 1 else 0,?_,?_⟩
    · intro k
      by_cases hk : k=j <;> simp [hk]
    · simp [ite_smul]
  · intro i j hi hj
    rw [rowLin_rv] at hi hj
    obtain ⟨p,hp⟩ := cross i j (by exact_mod_cast hi) (by exact_mod_cast hj)
    have H := int_conic_sound w _ p hp
    rwa [cast_cross] at H

#print axioms int_cut_sound

/-- A checked positive row/column inverse gives the completeness of the
initial simplicial cone. `d` clears the rational inverse denominators. -/
theorem int_initial_sound {n : ℕ} (rows rays : Fin n → Fin n → ℤ) (c : Fin n → ℤ) (d : ℤ)
    (hd : 0 < d) (hc : ∀ j, 0 ≤ c j)
    (hi : ∀ i k, d*(if i=k then 1 else 0) = ∑ j, c j * rays j i * rows j k)
    (x : Fin n → ℝ) (hx : ∀ j, 0 ≤ rowLin (rows j) x) :
    InConicSpan (fun j => rv (rays j)) x := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  let a (j : Fin n) := ((c j : ℝ) * rowLin (rows j) x)/(d : ℝ)
  refine ⟨a,fun j => div_nonneg (mul_nonneg (by exact_mod_cast hc j) (hx j)) hd'.le,?_⟩
  funext i
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,rv]
  apply mul_left_cancel₀ (ne_of_gt hd')
  have hR (k : Fin n) : (d : ℝ)*(if i=k then 1 else 0) =
      ∑ j, (c j : ℝ) * (rays j i : ℝ) * (rows j k : ℝ) := by
    have hh := congrArg (fun z : ℤ => (z : ℝ)) (hi i k)
    by_cases hh' : i=k <;> simpa [hh'] using hh
  calc
    (d : ℝ)*x i = ∑ k, (d : ℝ)*(if i=k then 1 else 0)*x k := by
      simp only [mul_ite,mul_one,mul_zero,ite_mul]
      simp [eq_comm]
    _ = ∑ k, (∑ j, (c j : ℝ)*(rays j i : ℝ)*(rows j k : ℝ))*x k := by
      simp only [hR]
    _ = ∑ j, ∑ k, (c j : ℝ)*(rays j i : ℝ)*(rows j k : ℝ)*x k := by
      simp only [Finset.sum_mul]
      exact Finset.sum_comm
    _ = ∑ j, (c j : ℝ)*rowLin (rows j) x*(rays j i : ℝ) := by
      apply Finset.sum_congr rfl
      intro j _
      change (∑ k, (c j : ℝ)*(rays j i : ℝ)*(rows j k : ℝ)*x k) =
        (c j : ℝ)*(∑ k, (rows j k : ℝ)*x k)*(rays j i : ℝ)
      rw [Finset.mul_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = (d : ℝ) * ∑ j, a j * (rays j i : ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      dsimp only [a]
      field_simp [ne_of_gt hd']
      <;> ring

#print axioms int_initial_sound


structure SparseConicWitness (m : ℕ) where
  den : ℤ
  data : List (Fin m × ℤ)

def sparseGather {m : ℕ} (g : List (Fin m × ℤ)) (j : Fin m) : ℤ :=
  (g.map (fun z => if j=z.1 then z.2 else 0)).sum

theorem sparseGather_nonneg {m : ℕ} (g : List (Fin m × ℤ))
    (h : ∀ z∈g, 0≤z.2) (j : Fin m) : 0≤sparseGather g j := by
  unfold sparseGather
  apply List.sum_nonneg
  intro x hx
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
  split
  · exact h z hz
  · exact le_rfl

theorem sparseGather_dot {m : ℕ} (g : List (Fin m × ℤ)) (f : Fin m → ℤ) :
    (∑ r, sparseGather g r * f r) = (g.map (fun z => z.2*f z.1)).sum := by
  induction g with
  | nil => simp [sparseGather]
  | cons z g ih =>
    have h (r : Fin m) :
        sparseGather (z::g) r * f r =
          (if r=z.1 then z.2*f r else 0)+sparseGather g r*f r := by
      simp only [sparseGather,List.map_cons,List.sum_cons,add_mul]
      split <;> simp_all
    simp_rw [h,Finset.sum_add_distrib,ih]
    simp

def SparseConicValid {m : ℕ} (w : Fin m → K → ℤ) (x : K → ℤ)
    (p : SparseConicWitness m) : Prop :=
  0<p.den ∧ (p.data.all (fun z => decide (0≤z.2)) = true) ∧
    (∀ i, p.den*x i=(p.data.map (fun z => z.2*w z.1 i)).sum)

instance {m : ℕ} (w : Fin m → K → ℤ) (x : K → ℤ) (p : SparseConicWitness m) :
    Decidable (SparseConicValid w x p) := by unfold SparseConicValid; infer_instance

theorem sparse_conic_valid_full {m : ℕ} (w : Fin m → K → ℤ) (x : K → ℤ)
    (p : SparseConicWitness m) (h : SparseConicValid w x p) :
    IntConicValid w x ⟨p.den,sparseGather p.data⟩ := by
  rcases h with ⟨hd,hn,he⟩
  refine ⟨hd,?_,?_⟩
  · apply sparseGather_nonneg
    intro z hz
    exact of_decide_eq_true (List.all_eq_true.mp hn z hz)
  · intro i
    change p.den*x i = ∑ j, sparseGather p.data j * w j i
    rw [sparseGather_dot]
    exact he i

theorem sparse_cut_sound {a b : ℕ} (v : Fin a → K → ℤ) (w : Fin b → K → ℤ) (r : K → ℤ)
    (surv : ∀ i, 0 ≤ zscore r (v i) → ∃ j, ∀ k, w j k=v i k)
    (cross : ∀ i j, 0 < zscore r (v i) → zscore r (v j) < 0 →
      ∃ p : SparseConicWitness b, SparseConicValid w (zcross r (v i) (v j)) p)
    (x : K → ℝ) (hx : InConicSpan (fun i => rv (v i)) x) (hl : 0≤rowLin r x) :
    InConicSpan (fun j => rv (w j)) x := by
  apply int_cut_sound v w r surv _ x hx hl
  intro i j hi hj
  obtain ⟨p,hp⟩ := cross i j hi hj
  exact ⟨_, sparse_conic_valid_full _ _ _ hp⟩

#print axioms sparse_cut_sound

end
end MathProofs.ThreeWiseFour.Cone
