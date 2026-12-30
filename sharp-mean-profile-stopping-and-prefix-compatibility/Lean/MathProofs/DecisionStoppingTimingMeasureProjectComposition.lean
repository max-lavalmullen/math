import MathProofs.DecisionStoppingTimingMeasurePrefix
namespace DecisionStoppingTiming.MeasureCoupling
open MeasureTheory
noncomputable section
universe u
variable {A:ℕ→Type u} [∀ k,MeasurableSpace (A k)]

theorem project_trans (n j i:ℕ) (IJ:i≤j) (JN:j≤n) (x:History A n):
    project A j i IJ (project A n j JN x)=project A n i (IJ.trans JN) x:=by
  induction n with
  | zero =>
    have Z:j=0:=by omega
    have Z':i=0:=by omega
    subst j;subst i;rfl
  | succ n ih =>
    by_cases E:j=n+1
    · subst j
      simp [project]
    · have L:j≤n:=by omega
      have I:i≤n:=IJ.trans L
      have E':i≠n+1:=by omega
      have Q:project A (n+1) j JN x=project A n j L x.1:=by simp [project,E]
      have Q':project A (n+1) i (IJ.trans JN) x=project A n i I x.1:=by simp [project,E']
      rw [Q,Q']
      exact ih L x.1

def finiteProjection (n k:ℕ):History A n→History A (min k n):=
  project A n (min k n) (min_le_right k n)

def prefixFiltration (n:ℕ):Filtration ℕ (inferInstance:MeasurableSpace (History A n)) where
  seq k:=MeasurableSpace.comap (finiteProjection (A:=A) n k) inferInstance
  mono' := by
    intro i j IJ
    intro s HS
    obtain ⟨t,TM,TE⟩:=MeasurableSpace.measurableSet_comap.mp HS
    let g:=project A (min j n) (min i n) (min_le_min_right n IJ)
    refine MeasurableSpace.measurableSet_comap.mpr ⟨g⁻¹' t,(project_measurable _ _ _ ) TM,?_⟩
    rw [←TE]
    ext x
    change (g (finiteProjection n j x)∈t ↔ finiteProjection n i x∈t)
    rw [show g (finiteProjection (A:=A) n j x)=finiteProjection n i x from project_trans _ _ _ _ _ x]
  le' := by
    intro k s HS
    obtain ⟨t,TM,rfl⟩:=MeasurableSpace.measurableSet_comap.mp HS
    exact project_measurable _ _ _ TM

#print axioms project_trans
#print axioms prefixFiltration
end
end DecisionStoppingTiming.MeasureCoupling
