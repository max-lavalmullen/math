import MathProofs.OrderValueMovingGuards
import MathProofs.OrderValueMovingKnotDirection
import MathProofs.OrderValueNeighbourhoodGrid
namespace OrderValue
open Set Finset
noncomputable section
def movingBasePanels (s:ℝ)(i:Fin 3):Fin 19→ℝ:=
  (![fourPanel (movingB s) baseC baseD,fourPanel (movingA s) baseC baseD,
    fourPanel (movingA s) (movingB s) baseD]:Fin 3→Fin 19→ℝ) i

def movingBaseGuards (s:ℝ)(i:Fin 3):Fin 8→ℝ:=(![guardA,movingGuardB s,guardC]:Fin 3→Fin 8→ℝ) i
def movingBaseGrid (s:ℝ)(i:Fin 3):Fin 27→ℝ:=movingGrid (movingBasePanels s i) (movingBaseGuards s i)
def movingActualGrid (s:ℝ)(F:Fin 4→ℝ→ℝ)(i:Fin 3):Fin 27→ℝ:=movingGrid (actualPanels F i) (movingBaseGuards s i)
def movingBaseStages (s:ℝ):Fin 4→ℝ→ℝ:= ![movingA s,movingB s,baseC,baseD]

def movingKnotLabels (s:ℝ):KnotLabels 27 where
  A:=fun j=>if movingBaseGrid s 0 j=0 then some 0 else none
  B:=fun j=>if movingBaseGrid s 1 j=s then some 0 else if movingBaseGrid s 1 j=movingHi s then some 1 else none
  C:=fun j=>if movingBaseGrid s 2 j=1 then some 0 else none

theorem moving_labels_A (s:ℝ)(j:Fin 27):(movingKnotLabels s).A j=some 0↔movingBaseGrid s 0 j=0:=by
  unfold movingKnotLabels
  by_cases h:movingBaseGrid s 0 j=0 <;> simp [h]

theorem moving_labels_BL (s:ℝ)(j:Fin 27):(movingKnotLabels s).B j=some 0↔movingBaseGrid s 1 j=s:=by
  unfold movingKnotLabels
  by_cases h:movingBaseGrid s 1 j=s <;> by_cases h':movingBaseGrid s 1 j=movingHi s <;> simp [h,h']

theorem moving_labels_BH (s:ℝ)(j:Fin 27)(h:MovingBaseFacts s):(movingKnotLabels s).B j=some 1↔movingBaseGrid s 1 j=movingHi s:=by
  unfold movingKnotLabels
  by_cases hl:movingBaseGrid s 1 j=s
  · have hh:movingBaseGrid s 1 j≠movingHi s:=by rw [hl];have a:=h.aHi;have c:=h.cLo;linarith
    have hn:s≠movingHi s:=by have a:=h.aHi;have c:=h.cLo;linarith
    simp [hl,hn]
  · simp [hl]

theorem moving_labels_C (s:ℝ)(j:Fin 27):(movingKnotLabels s).C j=some 0↔movingBaseGrid s 2 j=1:=by
  unfold movingKnotLabels
  by_cases h:movingBaseGrid s 2 j=1 <;> simp [h]

/-- Every originally evaluated continuation lies on the labelled grid,
with uniform O(e) distance to its fixed base counterpart. -/
theorem moving_neighborhood_panels (s e M:ℝ)(h:MovingBaseFacts s)(ep:0<e)(Mp:0≤M)
    (small:100*(M+1)*e≤1/100)
    (F:Fin 4→ℝ→ℝ)
    (lip:∀ i x y,|F i x-F i y|≤|x-y|)(nn:∀ i t,0≤t→0≤F i t)
    (close:∀ (i:Fin 3) t,0≤t→t≤5→|F (Fin.castAdd 1 i) t-movingBaseStages s (Fin.castAdd 1 i) t|≤M*e)
    (closeD:∀ t,0≤t→t≤5→|F 3 t-baseD t|≤e):
    ∀ i:Fin 3,∀ j:Fin 19,
      (0≤actualPanels F i j ∧ actualPanels F i j≤5) ∧
      |actualPanels F i j-movingBasePanels s i j|≤3*(M+1)*e:=by
  let δ:ℝ:=(M+1)*e
  have δp:0≤δ:=by dsimp [δ];positivity
  have E:∀ i:Fin 3,∀ t,0≤t→t≤4→|F (Fin.castAdd 1 i) t-movingBaseStages s (Fin.castAdd 1 i) t|≤δ:=by
    intro i t ht h4
    exact (close i t ht (by linarith)).trans (by dsimp [δ];nlinarith)
  have D:∀ t,0≤t→t≤4→|F 3 t-baseD t|≤δ:=by
    intro t ht h4
    exact (closeD t ht (by linarith)).trans (by dsimp [δ];nlinarith)
  obtain ⟨bA,bB,bC,bD⟩:=moving_base_bounds s h
  have T0:=four_panel_close_bounded (movingB s) baseC baseD (F 1) (F 2) (F 3)
    1 1 1 δ δ δ 4 (by norm_num) (by norm_num) (by norm_num) δp δp δp (by norm_num)
    bB (lip 1) (E 1) bC (lip 2) (E 2) bD (lip 3) D
  have T1:=four_panel_close_bounded (movingA s) baseC baseD (F 0) (F 2) (F 3)
    1 1 1 δ δ δ 4 (by norm_num) (by norm_num) (by norm_num) δp δp δp (by norm_num)
    bA (lip 0) (E 0) bC (lip 2) (E 2) bD (lip 3) D
  have T2:=four_panel_close_bounded (movingA s) (movingB s) baseD (F 0) (F 1) (F 3)
    1 1 1 δ δ δ 4 (by norm_num) (by norm_num) (by norm_num) δp δp δp (by norm_num)
    bA (lip 0) (E 0) bB (lip 1) (E 1) bD (lip 3) D
  have ds:3*δ≤1:=by dsimp [δ];nlinarith only [small,ep,Mp]
  intro i j
  fin_cases i
  · have T:=T0 j
    have N:=four_panel_nonneg (F 1) (F 2) (F 3) (nn 1) (nn 2) (nn 3) j
    change (0≤fourPanel (F 1) (F 2) (F 3) j ∧ fourPanel (F 1) (F 2) (F 3) j≤5) ∧
      |fourPanel (F 1) (F 2) (F 3) j-fourPanel (movingB s) baseC baseD j|≤3*(M+1)*e
    refine ⟨⟨N,by linarith only [T.1.2,(abs_le.mp T.2).2,ds]⟩,?_⟩
    dsimp [δ] at T
    linarith only [T.2]
  · have T:=T1 j
    have N:=four_panel_nonneg (F 0) (F 2) (F 3) (nn 0) (nn 2) (nn 3) j
    change (0≤fourPanel (F 0) (F 2) (F 3) j ∧ fourPanel (F 0) (F 2) (F 3) j≤5) ∧
      |fourPanel (F 0) (F 2) (F 3) j-fourPanel (movingA s) baseC baseD j|≤3*(M+1)*e
    refine ⟨⟨N,by linarith only [T.1.2,(abs_le.mp T.2).2,ds]⟩,?_⟩
    dsimp [δ] at T
    linarith only [T.2]
  · have T:=T2 j
    have N:=four_panel_nonneg (F 0) (F 1) (F 3) (nn 0) (nn 1) (nn 3) j
    change (0≤fourPanel (F 0) (F 1) (F 3) j ∧ fourPanel (F 0) (F 1) (F 3) j≤5) ∧
      |fourPanel (F 0) (F 1) (F 3) j-fourPanel (movingA s) (movingB s) baseD j|≤3*(M+1)*e
    refine ⟨⟨N,by linarith only [T.1.2,(abs_le.mp T.2).2,ds]⟩,?_⟩
    dsimp [δ] at T
    linarith only [T.2]

theorem moving_actual_grid_bounds (s:ℝ)(F:Fin 4→ℝ→ℝ)(h:MovingBaseFacts s)
    (P:∀ i:Fin 3,∀ j:Fin 19,0≤actualPanels F i j ∧ actualPanels F i j≤5):
    ∀ i:Fin 3,∀ j:Fin 27,0≤movingActualGrid s F i j ∧ movingActualGrid s F i j≤5:=by
  obtain ⟨gA,gB,gC⟩:=moving_guard_bounds s h
  intro i
  apply grid_bounds _ _ 5 (P i)
  fin_cases i
  · exact gA
  · exact gB
  · exact gC

theorem moving_guards_endpoints (s:ℝ)(i:Fin 3):movingBaseGuards s i 0=0 ∧ movingBaseGuards s i 1=5:=by
  fin_cases i <;> exact ⟨rfl,rfl⟩


#print axioms moving_neighborhood_panels
#print axioms moving_actual_grid_bounds
end
end OrderValue
