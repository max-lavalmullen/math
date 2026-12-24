import MathProofs.OrderValueBaseGuards
import MathProofs.OrderValueGridCluster
import MathProofs.OrderValuePanelCloseBounded
import MathProofs.OrderValueUniformSharpWitness
import MathProofs.OrderValueKnotDirection
namespace OrderValue
open Set Finset
noncomputable section

def basePanels (s:ℝ)(i:Fin 3):Fin 19→ℝ:=
  (![fourPanel (baseB s) baseC baseD,fourPanel (baseA s) baseC baseD,
    fourPanel (baseA s) (baseB s) baseD]:Fin 3→Fin 19→ℝ) i

def actualPanels (F:Fin 4→ℝ→ℝ)(i:Fin 3):Fin 19→ℝ:=
  (![fourPanel (F 1) (F 2) (F 3),fourPanel (F 0) (F 2) (F 3),
    fourPanel (F 0) (F 1) (F 3)]:Fin 3→Fin 19→ℝ) i

def baseGuards (s:ℝ)(i:Fin 3):Fin 8→ℝ:=(![guardA,guardB s,guardC]:Fin 3→Fin 8→ℝ) i
def baseGrid (s:ℝ)(i:Fin 3):Fin 27→ℝ:=movingGrid (basePanels s i) (baseGuards s i)
def actualGrid (s:ℝ)(F:Fin 4→ℝ→ℝ)(i:Fin 3):Fin 27→ℝ:=movingGrid (actualPanels F i) (baseGuards s i)
def baseStages (s:ℝ):Fin 4→ℝ→ℝ:= ![baseA s,baseB s,baseC,baseD]

def fixedKnotLabels (s:ℝ):KnotLabels 27 where
  A:=fun j=>if baseGrid s 0 j=0 then some 0 else none
  B:=fun j=>if baseGrid s 1 j=jLo s then some 0 else if baseGrid s 1 j=jHi s then some 1 else none
  C:=fun j=>if baseGrid s 2 j=1 then some 0 else none

theorem fixed_labels_A (s:ℝ)(j:Fin 27):(fixedKnotLabels s).A j=some 0↔baseGrid s 0 j=0:=by
  unfold fixedKnotLabels
  by_cases h:baseGrid s 0 j=0 <;> simp [h]

theorem fixed_labels_BL (s:ℝ)(j:Fin 27):(fixedKnotLabels s).B j=some 0↔baseGrid s 1 j=jLo s:=by
  unfold fixedKnotLabels
  by_cases h:baseGrid s 1 j=jLo s <;> by_cases h':baseGrid s 1 j=jHi s <;> simp [h,h']

theorem fixed_labels_BH (s:ℝ)(j:Fin 27)(h:SharpBaseFacts s):(fixedKnotLabels s).B j=some 1↔baseGrid s 1 j=jHi s:=by
  unfold fixedKnotLabels
  by_cases hl:baseGrid s 1 j=jLo s
  · have hh:baseGrid s 1 j≠jHi s:=by rw [hl];have a:=h.aHi;have c:=h.cLo;linarith
    have hn:jLo s≠jHi s:=by have a:=h.aHi;have c:=h.cLo;linarith
    simp [hl,hn]
  · simp [hl]

theorem fixed_labels_C (s:ℝ)(j:Fin 27):(fixedKnotLabels s).C j=some 0↔baseGrid s 2 j=1:=by
  unfold fixedKnotLabels
  by_cases h:baseGrid s 2 j=1 <;> simp [h]

/-- Every originally evaluated continuation lies on the labelled grid,
with uniform O(e) distance to its fixed base counterpart. -/
theorem neighborhood_panels (s e M:ℝ)(h:SharpBaseFacts s)(ep:0<e)(Mp:0≤M)
    (small:100*(M+1)*e≤1/100)
    (F:Fin 4→ℝ→ℝ)
    (lip:∀ i x y,|F i x-F i y|≤|x-y|)(nn:∀ i t,0≤t→0≤F i t)
    (close:∀ (i:Fin 3) t,0≤t→t≤5→|F (Fin.castAdd 1 i) t-baseStages s (Fin.castAdd 1 i) t|≤M*e)
    (closeD:∀ t,0≤t→t≤5→|F 3 t-baseD t|≤e):
    ∀ i:Fin 3,∀ j:Fin 19,
      (0≤actualPanels F i j ∧ actualPanels F i j≤5) ∧
      |actualPanels F i j-basePanels s i j|≤3*(M+1)*e:=by
  let δ:ℝ:=(M+1)*e
  have δp:0≤δ:=by dsimp [δ];positivity
  have E:∀ i:Fin 3,∀ t,0≤t→t≤4→|F (Fin.castAdd 1 i) t-baseStages s (Fin.castAdd 1 i) t|≤δ:=by
    intro i t ht h4
    exact (close i t ht (by linarith)).trans (by dsimp [δ];nlinarith)
  have D:∀ t,0≤t→t≤4→|F 3 t-baseD t|≤δ:=by
    intro t ht h4
    exact (closeD t ht (by linarith)).trans (by dsimp [δ];nlinarith)
  obtain ⟨bA,bB,bC,bD⟩:=base_bounds s h
  have T0:=four_panel_close_bounded (baseB s) baseC baseD (F 1) (F 2) (F 3)
    1 1 1 δ δ δ 4 (by norm_num) (by norm_num) (by norm_num) δp δp δp (by norm_num)
    bB (lip 1) (E 1) bC (lip 2) (E 2) bD (lip 3) D
  have T1:=four_panel_close_bounded (baseA s) baseC baseD (F 0) (F 2) (F 3)
    1 1 1 δ δ δ 4 (by norm_num) (by norm_num) (by norm_num) δp δp δp (by norm_num)
    bA (lip 0) (E 0) bC (lip 2) (E 2) bD (lip 3) D
  have T2:=four_panel_close_bounded (baseA s) (baseB s) baseD (F 0) (F 1) (F 3)
    1 1 1 δ δ δ 4 (by norm_num) (by norm_num) (by norm_num) δp δp δp (by norm_num)
    bA (lip 0) (E 0) bB (lip 1) (E 1) bD (lip 3) D
  have ds:3*δ≤1:=by dsimp [δ];nlinarith only [small,ep,Mp]
  intro i j
  fin_cases i
  · have T:=T0 j
    have N:=four_panel_nonneg (F 1) (F 2) (F 3) (nn 1) (nn 2) (nn 3) j
    change (0≤fourPanel (F 1) (F 2) (F 3) j ∧ fourPanel (F 1) (F 2) (F 3) j≤5) ∧
      |fourPanel (F 1) (F 2) (F 3) j-fourPanel (baseB s) baseC baseD j|≤3*(M+1)*e
    refine ⟨⟨N,by linarith only [T.1.2,(abs_le.mp T.2).2,ds]⟩,?_⟩
    dsimp [δ] at T
    linarith only [T.2]
  · have T:=T1 j
    have N:=four_panel_nonneg (F 0) (F 2) (F 3) (nn 0) (nn 2) (nn 3) j
    change (0≤fourPanel (F 0) (F 2) (F 3) j ∧ fourPanel (F 0) (F 2) (F 3) j≤5) ∧
      |fourPanel (F 0) (F 2) (F 3) j-fourPanel (baseA s) baseC baseD j|≤3*(M+1)*e
    refine ⟨⟨N,by linarith only [T.1.2,(abs_le.mp T.2).2,ds]⟩,?_⟩
    dsimp [δ] at T
    linarith only [T.2]
  · have T:=T2 j
    have N:=four_panel_nonneg (F 0) (F 1) (F 3) (nn 0) (nn 1) (nn 3) j
    change (0≤fourPanel (F 0) (F 1) (F 3) j ∧ fourPanel (F 0) (F 1) (F 3) j≤5) ∧
      |fourPanel (F 0) (F 1) (F 3) j-fourPanel (baseA s) (baseB s) baseD j|≤3*(M+1)*e
    refine ⟨⟨N,by linarith only [T.1.2,(abs_le.mp T.2).2,ds]⟩,?_⟩
    dsimp [δ] at T
    linarith only [T.2]

theorem actual_grid_bounds (s:ℝ)(F:Fin 4→ℝ→ℝ)(h:SharpBaseFacts s)
    (P:∀ i:Fin 3,∀ j:Fin 19,0≤actualPanels F i j ∧ actualPanels F i j≤5):
    ∀ i:Fin 3,∀ j:Fin 27,0≤actualGrid s F i j ∧ actualGrid s F i j≤5:=by
  obtain ⟨gA,gB,gC⟩:=guard_bounds s h
  intro i
  apply grid_bounds _ _ 5 (P i)
  fin_cases i
  · exact gA
  · exact gB
  · exact gC

theorem guards_endpoints (s:ℝ)(i:Fin 3):baseGuards s i 0=0 ∧ baseGuards s i 1=5:=by
  fin_cases i <;> exact ⟨rfl,rfl⟩

#print axioms neighborhood_panels
#print axioms actual_grid_bounds
end
end OrderValue
