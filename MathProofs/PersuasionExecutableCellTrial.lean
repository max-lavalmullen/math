import MathProofs.PersuasionTrialQueryTrees
import MathProofs.PersuasionTightenedChartCandidate
import Mathlib.Data.Finset.Sort

/-! A single decoded cell trial is a literal rational query tree. It
validates the seed and chord endpoints, checks their observed labels,
fits rows, rejects degenerate/non-interior candidates, and asks every
exact vertex. A fixed grade counts all possible questions regardless of
invalid inputs or early failure. -/
namespace JointPriorBiasPersuasion
open Set Matrix
universe uq uy ur
namespace QueryPlan
variable {Q : Type uq} {Y : Type uy} {R : Type ur}

def pad {n m : ℕ} (h : n≤m) (p : QueryPlan Q Y R n) : QueryPlan Q Y R m :=
  (Nat.sub_add_cancel h) ▸ widen (m-n) p

theorem eval_pad (respond : Q → Y) {n m : ℕ} (h : n≤m) (p : QueryPlan Q Y R n) :
    eval respond (pad h p)=eval respond p := by simp [pad,eval_cast]

def mapOptionResult {S : Type*} (f : R → S) {n : ℕ} :
    QueryPlan Q Y (Option R) n → QueryPlan Q Y (Option S) n :=
  mapResult (Option.map f)

end QueryPlan

variable {d : ℕ} {A : Type*} [DecidableEq A]

def templateEndpoints (cell : RationalCellTemplate d) : List (Fin d → ℚ) :=
  cell.2.flatMap fun g ↦ List.ofFn g.2

theorem templateEndpoints_mem (cell : RationalCellTemplate d) (q : Fin d → ℚ) :
    q∈templateEndpoints cell ↔ ∃ g∈cell.2, ∃ i : Fin d, g.2 i=q := by
  simp [templateEndpoints,List.mem_ofFn]

theorem templateEndpoints_length (cell : RationalCellTemplate d) :
    (templateEndpoints cell).length=cell.2.length*d := by
  unfold templateEndpoints
  induction cell.2 with
  | nil => simp
  | cons g gs ih => simp [List.flatMap_cons,ih,Nat.add_mul,Nat.add_comm]

def templateVertexBound (d m : ℕ) : ℕ := 2^(d+1+(d+1+m))

def checkSeedEndpointLabels (a : A) (cell : RationalCellTemplate d) :
    QueryPlan (Fin d → ℚ) A Bool ((templateEndpoints cell).length+1) :=
  .ask cell.1 fun y ↦ if y=a then QueryPlan.mapResult
    (fun ys ↦ ys.all fun y ↦ decide (y≠a))
    (QueryPlan.askList _ _ (templateEndpoints cell))
  else .done false

theorem eval_checkSeedEndpointLabels (label : (Fin d → ℚ) → A)
    (a : A) (cell : RationalCellTemplate d) :
    QueryPlan.eval label (checkSeedEndpointLabels a cell)=true ↔
      label cell.1=a ∧ ∀ q∈templateEndpoints cell, label q≠a := by
  by_cases h : label cell.1=a
  · simp [checkSeedEndpointLabels,QueryPlan.eval,h,QueryPlan.eval_mapResult,QueryPlan.eval_askList,List.all_eq_true]
  · simp [checkSeedEndpointLabels,QueryPlan.eval,h]

structure RationalTrialCandidate (d m : ℕ) where
  seed : Fin d → ℚ
  rows : Fin m → RationalRow d
  inset : ℚ

def RationalTrialCandidate.body {m : ℕ} (c : RationalTrialCandidate d m) : Set (Fin d → ℝ) :=
  tightenedChartCandidate c.rows c.inset

def resolvedRows (rs : List (Option (RationalRow d))) :
    Fin rs.length → RationalRow d :=
  fun i ↦ (rs.get i).getD (fun _ ↦ 0,0)

def codeOrder {X : Type*} [Encodable X] (x y : X) : Prop :=
  Encodable.encode x ≤ Encodable.encode y

instance {X : Type*} [Encodable X] : DecidableRel (@codeOrder X _) :=
  fun x y ↦ inferInstanceAs (Decidable (Encodable.encode x ≤ Encodable.encode y))
instance {X : Type*} [Encodable X] : IsTotal X codeOrder :=
  ⟨fun x y ↦ le_total (Encodable.encode x) (Encodable.encode y)⟩
instance {X : Type*} [Encodable X] : IsTrans X codeOrder :=
  ⟨fun _ _ _ ↦ le_trans⟩
instance {X : Type*} [Encodable X] : IsAntisymm X codeOrder :=
  ⟨fun _ _ h₁ h₂ ↦ Encodable.encode_injective (le_antisymm h₁ h₂)⟩

def orderedTrialVertices {m : ℕ} (c : RationalTrialCandidate d m) : List (Fin d → ℚ) :=
  (tightenedChartVertices c.rows c.inset).sort codeOrder

@[simp] theorem mem_orderedTrialVertices {m : ℕ} (c : RationalTrialCandidate d m) (q : Fin d → ℚ) :
    q∈orderedTrialVertices c ↔ q∈tightenedChartVertices c.rows c.inset :=
  Finset.mem_sort codeOrder

@[simp] theorem length_orderedTrialVertices {m : ℕ} (c : RationalTrialCandidate d m) :
    (orderedTrialVertices c).length=(tightenedChartVertices c.rows c.inset).card :=
  Finset.length_sort codeOrder

def verifyCandidateVertices (a : A) {m : ℕ} (c : RationalTrialCandidate d m) :
    QueryPlan (Fin d → ℚ) A (Option (RationalTrialCandidate d m)) (templateVertexBound d m) :=
  if candidateSeedPasses c.rows c.inset c.seed then
    let b := QueryPlan.checkVertexLabelPlan a (orderedTrialVertices c)
    QueryPlan.pad (by simpa [templateVertexBound] using tightenedChartVertices_card_le c.rows c.inset)
      (QueryPlan.mapResult (fun yes ↦ if yes then some c else none) b)
  else .done none

theorem eval_verifyCandidateVertices (label : (Fin d → ℚ) → A) (a : A)
    {m : ℕ} (c : RationalTrialCandidate d m) :
    QueryPlan.eval label (verifyCandidateVertices a c)=some c ↔
      candidateSeedPasses c.rows c.inset c.seed ∧
        ∀ q∈tightenedChartVertices c.rows c.inset, label q=a := by
  by_cases hc : candidateSeedPasses c.rows c.inset c.seed
  · simp only [verifyCandidateVertices,hc,if_pos,QueryPlan.eval_pad,QueryPlan.eval_mapResult,true_and]
    generalize hh : QueryPlan.eval label
      (QueryPlan.checkVertexLabelPlan a (orderedTrialVertices c))=b
    have H := QueryPlan.eval_checkVertexLabelPlan label a (orderedTrialVertices c)
    rw [hh] at H
    rw [show (if b then some c else none)=some c ↔ b=true by cases b <;> simp]
    simpa only [mem_orderedTrialVertices] using H
  · simp [verifyCandidateVertices,hc,QueryPlan.eval]

theorem verifyCandidateVertices_only_self (label : (Fin d → ℚ) → A) (a : A)
    {m : ℕ} (c r : RationalTrialCandidate d m)
    (h : QueryPlan.eval label (verifyCandidateVertices a c)=some r) : r=c := by
  by_cases hc : candidateSeedPasses c.rows c.inset c.seed
  · simp only [verifyCandidateVertices,hc,if_pos,QueryPlan.eval_pad,QueryPlan.eval_mapResult] at h
    split at h
    · exact (Option.some.inj h).symm
    · contradiction
  · simp [verifyCandidateVertices,hc,QueryPlan.eval] at h

def prepareCandidate (a : A) (seed : Fin d → ℚ) (T m : ℕ) (rs : List (Option (RationalRow d))) :
    QueryPlan (Fin d → ℚ) A (Option (RationalTrialCandidate d m)) (templateVertexBound d m) :=
  if h : rs.length=m ∧ rs.all Option.isSome then
    verifyCandidateVertices a ⟨seed,(fun i ↦ resolvedRows rs (Fin.cast h.1.symm i)),rationalInset d T⟩
  else .done none

def executableCellGrade (cell : RationalCellTemplate d) (T : ℕ) : ℕ :=
  (templateVertexBound d cell.2.length + cell.2.length*(d*horizonBisectionQueries d T)) +
    ((templateEndpoints cell).length+1)

def executableCellTrial (a : A) (cell : RationalCellTemplate d) (T : ℕ) :
    QueryPlan (Fin d → ℚ) A (Option (RationalTrialCandidate d cell.2.length)) (executableCellGrade cell T) :=
  if rationalOpenChart cell.1 ∧ (templateEndpoints cell).all (fun q ↦ decide (rationalOpenChart q)) then
    QueryPlan.bind (fun yes ↦ if yes then
      QueryPlan.bind (prepareCandidate a cell.1 T cell.2.length) (rationalCellGeometry a cell T)
      else .done none) (checkSeedEndpointLabels a cell)
  else .done none

theorem eval_executableCellTrial (label : (Fin d → ℚ) → A) (a : A)
    (cell : RationalCellTemplate d) (T : ℕ)
    (hgeom : rationalOpenChart cell.1 ∧ (templateEndpoints cell).all (fun q ↦ decide (rationalOpenChart q)))
    (hobs : label cell.1=a ∧ ∀ q∈templateEndpoints cell, label q≠a) :
    QueryPlan.eval label (executableCellTrial a cell T)=
      QueryPlan.eval label (prepareCandidate a cell.1 T cell.2.length
        (QueryPlan.eval label (rationalCellGeometry a cell T))) := by
  unfold executableCellTrial
  rw [if_pos hgeom,QueryPlan.eval_bind,(eval_checkSeedEndpointLabels label a cell).mpr hobs]
  simp only [ite_true,QueryPlan.eval_bind]

theorem executableCellTrial_vertex_sound (label : (Fin d → ℚ) → A) (a : A)
    (cell : RationalCellTemplate d) (T : ℕ) (r : RationalTrialCandidate d cell.2.length)
    (h : QueryPlan.eval label (executableCellTrial a cell T)=some r)
    {C : Set (Fin d → ℝ)} (hC : Convex ℝ C)
    (hl : ∀ q, ratVector q ∈ coordinateSimplex d → label q=a → ratVector q∈C) :
    r.body⊆C ∧ ratVector r.seed∈interior r.body ∧ 0<r.inset := by
  unfold executableCellTrial at h
  split at h
  swap
  · simp [QueryPlan.eval] at h
  rw [QueryPlan.eval_bind] at h
  split at h
  swap
  · simp [QueryPlan.eval] at h
  rw [QueryPlan.eval_bind] at h
  unfold prepareCandidate at h
  split at h
  swap
  · simp [QueryPlan.eval] at h
  have he := verifyCandidateVertices_only_self label a _ _ h
  subst r
  obtain ⟨hs,hv⟩ := (eval_verifyCandidateVertices label a _).mp h
  constructor
  · exact tightenedChartVertices_sound _ _ hC (fun q hq ↦ hl q
      (tightenedChartVertices_in_chart _ _ _ hq) (hv q hq))
  · exact ⟨candidateSeedPasses_interior _ _ _ hs,rationalInset_pos d T⟩

#print axioms eval_checkSeedEndpointLabels
#print axioms eval_verifyCandidateVertices
#print axioms eval_executableCellTrial
#print axioms executableCellTrial_vertex_sound
end JointPriorBiasPersuasion
