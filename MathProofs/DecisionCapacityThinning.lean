import MathProofs.DecisionCapacityMinimax
import MathProofs.DecisionStoppingAdviceUniformSubset
namespace DecisionCapacity
open Finset DecisionStoppingAdvice
noncomputable section
variable {K X A : Type} [Fintype K] [Fintype X] [Fintype A]
  [DecidableEq K] [DecidableEq X] [DecidableEq A] [Nonempty K] [Nonempty A]

def thinBook {m l : ℕ} (H : m ≤ l) (d : Fin l→A) (p : Equiv.Perm (Fin l)) : Fin m→A :=
  fun z=>d (p (Fin.castLE H z))

theorem thin_book_average (W : K→X→A→ℝ) (WN : ∀ k x a,0≤W k x a)
    (q : K→ℝ) (QN : ∀ k,0≤q k) {m l : ℕ} (M : 0 < m) (H : m ≤ l) (d : Fin l→A) :
    letI : Nonempty (Fin m):=⟨⟨0,M⟩⟩
    letI : Nonempty (Fin l):=⟨⟨0,M.trans_le H⟩⟩
    (m:ℝ)/l*bookValue W q d≤
      (∑ p : Equiv.Perm (Fin l),bookValue W q (thinBook H d p))/(Fintype.card (Equiv.Perm (Fin l)):ℝ) := by
  classical
  letI : Nonempty (Fin m):=⟨⟨0,M⟩⟩
  letI : Nonempty (Fin l):=⟨⟨0,M.trans_le H⟩⟩
  let V : X→ℝ := fun x=>(univ.image (fun z:Fin l=>bayesTable W q x (d z))).max' (by simp [univ_nonempty])
  have ATT (x : X) : ∃ j:Fin l,bayesTable W q x (d j)=V x := by
    obtain ⟨j,_,hj⟩:=mem_image.mp (max'_mem (univ.image (fun z:Fin l=>bayesTable W q x (d z))) (by simp [univ_nonempty]))
    exact ⟨j,hj⟩
  let j : X→Fin l := fun x=>Classical.choose (ATT x)
  have J (x : X) : bayesTable W q x (d (j x))=V x := Classical.choose_spec (ATT x)
  have N (x : X) (a : A) : 0≤bayesTable W q x a :=
    sum_nonneg fun k _=>mul_nonneg (QN k) (WN k x a)
  have B (p : Equiv.Perm (Fin l)) (x : X) :
    subsetHit (prefixSet l m) p (j x)*V x≤
      (univ.image (fun z:Fin m=>bayesTable W q x (thinBook H d p z))).max' (by simp [univ_nonempty]) := by
    by_cases h : j x∈permSubset (prefixSet l m) p
    · obtain ⟨k,hk,hj⟩:=mem_image.mp h
      have hk' : k.val < m := (mem_filter.mp hk).2
      let z : Fin m := ⟨k.val,hk'⟩
      have K : Fin.castLE H z=k:=Fin.ext rfl
      have E : thinBook H d p z=d (j x) := by unfold thinBook;rw [K,hj]
      rw [subsetHit,if_pos h,one_mul,←J x]
      have V:=book_score_dominates W q (thinBook H d p) x z
      rwa [E] at V
    · simp only [subsetHit,if_neg h,zero_mul]
      let z : Fin m:=⟨0,M⟩
      exact (N x (thinBook H d p z)).trans (book_score_dominates W q (thinBook H d p) x z)
  let C:ℝ:=Fintype.card (Equiv.Perm (Fin l))
  have CP : 0 < C:=by dsimp [C];exact_mod_cast (Fintype.card_pos (α:=Equiv.Perm (Fin l)))
  have I : (∑ p : Equiv.Perm (Fin l),∑ x,subsetHit (prefixSet l m) p (j x)*V x)≤
       ∑ p : Equiv.Perm (Fin l),bookValue W q (thinBook H d p) :=
    sum_le_sum fun p _=>sum_le_sum fun x _=>B p x
  have T : (∑ p : Equiv.Perm (Fin l),∑ x,subsetHit (prefixSet l m) p (j x)*V x)/C =
       (m:ℝ)/l*bookValue W q d := by
    rw [sum_comm,sum_div]
    simp_rw [←sum_mul,mul_div_right_comm]
    have E (x : X) : (∑ p : Equiv.Perm (Fin l),subsetHit (prefixSet l m) p (j x))/C=(m:ℝ)/l :=
      prefix_probability l m H (j x)
    simp_rw [E,←mul_sum]
    rfl
  rw [←T]
  exact div_le_div_of_nonneg_right I CP.le

theorem capacity_thinning (W : K→X→A→ℝ) (WN : ∀ k x a,0≤W k x a)
    {m l : ℕ} (M : 0 < m) (H : m ≤ l) (v : ℝ) (EX : SharedPass (Z:=Fin l) W v) :
    letI : Nonempty (Fin m):=⟨⟨0,M⟩⟩
    SharedPass (Z:=Fin m) W ((m:ℝ)/l*v) := by
  classical
  letI : Nonempty (Fin m):=⟨⟨0,M⟩⟩
  letI : Nonempty (Fin l):=⟨⟨0,M.trans_le H⟩⟩
  apply (shared_pass_iff_prior W _).2
  intro q hq
  obtain ⟨d,D⟩:=(shared_pass_iff_prior W v).1 EX q hq
  have T:=thin_book_average W WN q hq.1 M H d
  obtain ⟨p,_,hp⟩:=exists_max_image (univ : Finset (Equiv.Perm (Fin l))) (fun p=>bookValue W q (thinBook H d p)) univ_nonempty
  have C : 0<(Fintype.card (Equiv.Perm (Fin l)):ℝ) := by exact_mod_cast Fintype.card_pos
  have U : (∑ p : Equiv.Perm (Fin l),bookValue W q (thinBook H d p))/(Fintype.card (Equiv.Perm (Fin l)):ℝ)≤
      bookValue W q (thinBook H d p) := by
    apply (div_le_iff₀ C).2
    calc
      _ ≤ ∑ j : Equiv.Perm (Fin l),bookValue W q (thinBook H d p) := sum_le_sum fun j _=>hp j (mem_univ _)
      _ = _ := by simp [mul_comm]
  exact ⟨thinBook H d p,(mul_le_mul_of_nonneg_left D (by positivity)).trans (T.trans U)⟩

#print axioms thin_book_average
#print axioms capacity_thinning
end
end DecisionCapacity
