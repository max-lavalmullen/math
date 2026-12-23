import MathProofs.PersuasionRationalTrialData

/-! Form an actual finite tree of receiver-label requests. Coefficient
extraction uses the lower endpoint returned on each distinct chord. -/
namespace JointPriorBiasPersuasion
open Set
universe uq uy ur

namespace QueryPlan
variable {Q : Type uq} {Y : Type uy} {R : Type ur}

def collectFin (k : ℕ) : (m : ℕ) → (Fin m → QueryPlan Q Y R k) →
    QueryPlan Q Y (Fin m → R) (m*k)
  | 0, _ => .done Fin.elim0
  | m+1, ps =>
    Nat.succ_mul m k ▸ bind (fun r ↦ mapResult (Fin.cons r) (collectFin k m (fun i ↦ ps i.succ)))
      (ps 0)

theorem eval_collectFin (label : Q → Y) (k m : ℕ) (ps : Fin m → QueryPlan Q Y R k) :
    eval label (collectFin k m ps)=fun i ↦ eval label (ps i) := by
  induction m with
  | zero => funext i; exact Fin.elim0 i
  | succ m ih =>
    funext i
    simp only [collectFin,eval_cast,eval_bind,eval_mapResult,ih]
    exact Fin.cases rfl (fun _ ↦ rfl) i

def collectList {X : Type*} (k : ℕ) (f : X → QueryPlan Q Y R k) :
    (l : List X) → QueryPlan Q Y (List R) (l.length*k)
  | [] => .done []
  | x::xs => Nat.succ_mul xs.length k ▸
      bind (fun r ↦ mapResult (List.cons r) (collectList k f xs)) (f x)

theorem eval_collectList {X : Type*} (label : Q → Y) (k : ℕ) (f : X → QueryPlan Q Y R k)
    (xs : List X) : eval label (collectList k f xs)=xs.map (fun x ↦ eval label (f x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [collectList,eval_cast,eval_bind,eval_mapResult,ih,List.map_cons]

theorem rationalBisection_eval_congr {Q' : Type*} (q : ℚ → Q) (q' : ℚ → Q')
    (label : Q → Bool) (label' : Q' → Bool) (h : ∀ t, label (q t)=label' (q' t))
    (lo hi : ℚ) (n : ℕ) :
    eval label (rationalBisection q lo hi n)=eval label' (rationalBisection q' lo hi n) := by
  induction n generalizing lo hi with
  | zero => rfl
  | succ n ih =>
    simp only [rationalBisection,eval,h]
    split <;> exact ih _ _

end QueryPlan

variable {d : ℕ} {A : Type*} [DecidableEq A]

def observedRationalFacet (a : A) (seed : Fin d → ℚ) (g : RationalFacetGroup d) (T : ℕ) :
    QueryPlan (Fin d → ℚ) A (Fin d → Fin d → ℚ) (d*horizonBisectionQueries d T) :=
  QueryPlan.collectFin (horizonBisectionQueries d T) d fun i ↦
    QueryPlan.mapResult (fun out ↦ rationalChord seed (g.2 i) out.1)
      (QueryPlan.targetedRationalBisection a (clippedRationalChord seed (g.2 i))
        (horizonBisectionQueries d T))

theorem cast_observedRationalFacet (respond : (Fin d → ℝ) → A) (a : A)
    (seed : Fin d → ℚ) (g : RationalFacetGroup d) (T : ℕ) (i : Fin d) :
    ratVector (QueryPlan.eval (fun q ↦ respond (ratVector q)) (observedRationalFacet a seed g T) i) =
      let out := QueryPlan.eval (fun q ↦ decide (respond q=a))
        (rationalBisection (clipCoordinateChord (ratVector seed) (ratVector (g.2 i))) 0 1
          (horizonBisectionQueries d T))
      chord (ratVector seed) (ratVector (g.2 i)) (out.1:ℝ) := by
  rw [observedRationalFacet,QueryPlan.eval_collectFin]
  dsimp only
  rw [QueryPlan.eval_mapResult,QueryPlan.eval_targetedRationalBisection,cast_rationalChord]
  rw [QueryPlan.rationalBisection_eval_congr
    (clippedRationalChord seed (g.2 i))
    (clipCoordinateChord (ratVector seed) (ratVector (g.2 i)))
    (fun q ↦ decide (respond (ratVector q)=a)) (fun q ↦ decide (respond q=a))
    (fun q ↦ by dsimp only; rw [cast_clippedRationalChord])]

def rationalCellGeometry (a : A) (cell : RationalCellTemplate d) (T : ℕ) :
    QueryPlan (Fin d → ℚ) A (List (Option ((Fin d → ℚ) × ℚ)))
      (cell.2.length*(d*horizonBisectionQueries d T)) :=
  QueryPlan.collectList _ (fun g : RationalFacetGroup d ↦
    QueryPlan.mapResult (fun points ↦
      if (rationalFacetDesign points g.1).det=0 then none
      else some (rationalNormalizedFacet (rationalFacetCoefficients points g.1) g.1 cell.1))
      (observedRationalFacet a cell.1 g T)) cell.2

theorem eval_rationalCellGeometry (label : (Fin d → ℚ) → A) (a : A)
    (cell : RationalCellTemplate d) (T : ℕ) :
    QueryPlan.eval label (rationalCellGeometry a cell T)=cell.2.map (fun g ↦
      let points := QueryPlan.eval label (observedRationalFacet a cell.1 g T)
      if (rationalFacetDesign points g.1).det=0 then none
      else some (rationalNormalizedFacet (rationalFacetCoefficients points g.1) g.1 cell.1)) := by
  unfold rationalCellGeometry
  rw [QueryPlan.eval_collectList]
  simp_rw [QueryPlan.eval_mapResult]

#print axioms QueryPlan.eval_collectFin
#print axioms cast_observedRationalFacet
#print axioms eval_rationalCellGeometry
end JointPriorBiasPersuasion
