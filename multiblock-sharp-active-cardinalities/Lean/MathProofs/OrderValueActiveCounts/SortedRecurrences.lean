import MathProofs.OrderValueHeterogeneousSure.Main
import Mathlib.Data.Fin.Tuple.Basic
namespace OrderValue
namespace HeterogeneousSure
open Finset
noncomputable section
variable {α:Type*}[DecidableEq α]

/-- Every finite set of labels admits an injective enumeration in descending
payoff order, even when some payoffs coincide. -/
theorem descending_enumeration (c:α→NNReal)(n:ℕ)(S:Finset α)(h:S.card=n):
    ∃ v:Fin n↪α, (univ:Finset (Fin n)).map v=S ∧ Antitone (c∘v) :=by
  induction n generalizing S with
  | zero =>
    have e:S=∅:=card_eq_zero.mp h
    subst S
    refine ⟨⟨Fin.elim0,fun i=>Fin.elim0 i⟩,by simp,?_⟩
    intro i;exact Fin.elim0 i
  | succ n ih =>
    have ne:S.Nonempty:=card_pos.mp (by omega)
    obtain ⟨i,hi,imax⟩:=exists_max_image S c ne
    have hc:(S.erase i).card=n:=by rw [card_erase_of_mem hi,h];omega
    obtain ⟨w,hw,ha⟩:=ih (S.erase i) hc
    let v:Fin (n+1)↪α:=⟨Fin.cases i w,by
      intro a b
      refine Fin.cases ?_ (fun a=>?_) a <;> refine Fin.cases ?_ (fun b=>?_) b
      · intro _;rfl
      · intro e
        have J:w b∈S.erase i:=by rw [←hw];exact mem_map.mpr ⟨b,mem_univ _,rfl⟩
        have D:w b≠i:=(mem_erase.mp J).1
        exact False.elim (D e.symm)
      · intro e
        have J:w a∈S.erase i:=by rw [←hw];exact mem_map.mpr ⟨a,mem_univ _,rfl⟩
        have D:w a≠i:=(mem_erase.mp J).1
        exact False.elim (D e)
      · intro e
        exact congrArg Fin.succ (w.injective e)⟩
    refine ⟨v,?_,?_⟩
    · ext j
      constructor
      · intro hj
        obtain ⟨a,_,rfl⟩:=mem_map.mp hj
        refine Fin.cases ?_ (fun a=>?_) a
        · exact hi
        · have J:w a∈S.erase i:=by rw [←hw];exact mem_map.mpr ⟨a,mem_univ _,rfl⟩
          exact mem_of_mem_erase J
      · intro hj
        by_cases e:j=i
        · subst j;exact mem_map.mpr ⟨0,mem_univ _,rfl⟩
        · have J:j∈S.erase i:=mem_erase.mpr ⟨e,hj⟩
          rw [←hw] at J
          obtain ⟨a,_,rfl⟩:=mem_map.mp J
          exact mem_map.mpr ⟨a.succ,mem_univ _,rfl⟩
    · intro a
      refine Fin.cases ?_ (fun a=>?_) a
      · intro b
        refine Fin.cases ?_ (fun b=>?_) b
        · intro _; exact le_rfl
        · intro _
          have J:w b∈S.erase i:=by rw [←hw];exact mem_map.mpr ⟨b,mem_univ _,rfl⟩
          exact imax _ (mem_of_mem_erase J)
      · intro b
        refine Fin.cases ?_ (fun b=>?_) b
        · intro ab
          exact False.elim ((not_le_of_gt (Fin.succ_pos a)) ab)
        · intro ab
          exact ha (Fin.succ_le_succ_iff.mp ab)

variable {F:ℝ→ℝ}{c:α→NNReal}{B:ℝ}{U:Finset α}

/-- Transport the exact recurrences onto an arbitrary injective subfamily
with no change of the four Bellman values. -/
def restrictRecurrences {n:ℕ}(M:Recurrences F c B U)(v:Fin n↪α)
    (hv:(univ:Finset (Fin n)).map v⊆U):Recurrences F (c∘v) B univ where
  H S:=M.H (S.map v)
  R S:=M.R (S.map v)
  HB S:=M.HB (S.map v)
  RB S:=M.RB (S.map v)
  h_rec:=by
    intro S hs
    have E:=M.h_rec (S.map v) ((map_subset_map.mpr hs).trans hv)
    simpa [top,sup_map,Finset.sum_map,Function.comp_def,←map_erase] using E
  r_rec:=by
    intro S hs
    have E:=M.r_rec (S.map v) ((map_subset_map.mpr hs).trans hv)
    simpa [top,sup_map,Finset.sum_map,Function.comp_def,←map_erase] using E
  hb_rec:=by
    intro S hs
    have E:=M.hb_rec (S.map v) ((map_subset_map.mpr hs).trans hv)
    simpa [Finset.sum_map,Function.comp_def,←map_erase] using E
  rb_rec:=by
    intro S hs
    have E:=M.rb_rec (S.map v) ((map_subset_map.mpr hs).trans hv)
    simpa [Finset.sum_map,Function.comp_def,←map_erase] using E

#print axioms descending_enumeration
#print axioms restrictRecurrences
end
end HeterogeneousSure
end OrderValue
