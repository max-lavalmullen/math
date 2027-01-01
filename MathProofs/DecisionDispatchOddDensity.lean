import MathProofs.DecisionDispatchOddEnvelope
import MathProofs.DecisionDispatchMomentConverse
namespace DecisionDispatch
open Finset
noncomputable section
variable {J:Type} [Fintype J] [DecidableEq J]
def omitSet (i:J):Finset J:=({i}:Finset J)ᶜ
theorem omit_set_injective:Function.Injective (omitSet (J:=J)):=by
  intro i j h
  have E:=congrArg (fun s:Finset J=>sᶜ) h
  simpa [omitSet] using E
theorem omit_set_card (i:J): (omitSet i).card=Fintype.card J-1:=by simp [omitSet,card_compl]
theorem omit_set_nonempty (i:J) (hn:1<Fintype.card J):(omitSet i).Nonempty:=by
  apply card_pos.mp;rw [omit_set_card];omega
theorem omit_set_of_card (S:Finset J) (hn:0<Fintype.card J) (h:S.card=Fintype.card J-1):
    ∃ i:J,omitSet i=S:=by
  have E:Sᶜ.card=1:=by rw [card_compl,h];omega
  obtain ⟨i,hi⟩:=card_eq_one.mp E
  exact ⟨i,by unfold omitSet;rw [←hi,compl_compl]⟩
def remainingMoment (p:(J→Bool)→ℝ) (S:Finset J):ℝ:=∑ x,p x*walsh S x
theorem even_density_nonneg (p:(J→Bool)→ℝ) (pn:∀ x,0≤p x) (x:J→Bool):
    0 ≤ ∑ S:Finset J,if Even S.card then remainingMoment p S*walsh S x else 0 := by
  have H(y:J→Bool):(∑ S:Finset J,remainingMoment p S*walsh S y)=(Fintype.card (J→Bool):ℝ)*p y:=by
    have E:=walsh_expansion p y
    have N:(Fintype.card (J→Bool):ℝ)≠0:=by positivity
    unfold walshCoeff at E
    simp_rw [div_mul_eq_mul_div,←sum_div] at E
    have T:∑ S:Finset J,remainingMoment p S*walsh S y=p y*(Fintype.card (J→Bool):ℝ):=(div_eq_iff N).mp E
    linarith
  have E:(∑ S:Finset J,if Even S.card then remainingMoment p S*walsh S x else 0)=
      ((∑ S:Finset J,remainingMoment p S*walsh S x)+(∑ S:Finset J,remainingMoment p S*walsh S (fun i=> !(x i))))/2:=by
    rw [←sum_add_distrib,sum_div]
    apply sum_congr rfl;intro S _
    rw [walsh_global_flip]
    rcases Nat.even_or_odd S.card with he|ho
    · rw [if_pos he,he.neg_one_pow];ring
    · rw [if_neg (Nat.not_even_iff_odd.mpr ho),ho.neg_one_pow];ring
  rw [E,H,H]
  exact div_nonneg (add_nonneg (mul_nonneg (by positivity) (pn x)) (mul_nonneg (by positivity) (pn (fun i=> !(x i))))) (by norm_num)
/-- Positivity after averaging globally opposite fact vectors implies the
affine inequalities in the omitted-coordinate moments exactly. -/
theorem odd_high_density_positive (n k:ℕ) (hn:Fintype.card J=2*n+1) (hm:1≤n)
    (hk:2*n-2≤k) (p:(J→Bool)→ℝ) (pn:∀ x,0≤p x) (ps:∑ x,p x=1)
    (M:momentsUniform p (fun x i=>x i) k) (x:J→Bool):
    0≤1+∑ i,remainingMoment p (omitSet i)*omitChar i x:=by
  classical
  let A:Finset (Finset J):=univ.image omitSet
  have empty:∅∉A:=by
    intro H
    obtain ⟨i,_,E⟩:=mem_image.mp H
    exact (nonempty_iff_ne_empty.mp (omit_set_nonempty i (by omega))) E
  let g(S:Finset J):ℝ:=if Even S.card then remainingMoment p S*walsh S x else 0
  have P:0≤∑ S:Finset J,g S:=even_density_nonneg p pn x
  have E:∑ S∈insert ∅ A,g S=∑ S:Finset J,g S:=by
    apply sum_subset (subset_univ _)
    intro S _ snot
    have ne:S.Nonempty:=nonempty_iff_ne_empty.mpr (by intro H;subst S;exact snot (mem_insert_self _ _))
    by_cases ev:Even S.card
    · have small:S.card≤k:=by
        have U:S.card≤Fintype.card J:=card_le_univ _
        by_contra! N
        have h:S.card=Fintype.card J-1:=by obtain ⟨j,Q⟩:=ev;omega
        obtain ⟨i,hi⟩:=omit_set_of_card S (by omega) h
        exact snot (mem_insert_of_mem (mem_image.mpr ⟨i,mem_univ _,hi⟩))
      have Z:remainingMoment p S=0:=M S ne small
      simp [g,ev,Z]
    · simp [g,ev]
  rw [←E,sum_insert empty] at P
  have T:g ∅=1:=by simp [g,remainingMoment,walsh,ps]
  rw [T] at P
  have Q:∑ S∈A,g S=∑ i:J,remainingMoment p (omitSet i)*omitChar i x:=by
    unfold A
    rw [sum_image (fun i _ j _ h=>omit_set_injective h)]
    apply sum_congr rfl;intro i _
    have ev:Even (omitSet i).card:=by rw [omit_set_card,hn];exact ⟨n,by omega⟩
    change (if Even (omitSet i).card then remainingMoment p (omitSet i)*walsh (omitSet i) x else 0)=_
    rw [if_pos ev]
    rfl
  rwa [Q] at P
#print axioms omit_set_injective
#print axioms omit_set_card
#print axioms omit_set_of_card
#print axioms even_density_nonneg
#print axioms odd_high_density_positive
end
end DecisionDispatch
