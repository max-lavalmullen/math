import MathProofs.OrderValueFourOfferElevenPoint

namespace OrderValue
open MeasureTheory
noncomputable section

/-- Pair index and parity enumerate all 2m indices exactly. -/
def parityEquiv (m : ℕ) : Fin m × Fin 2 ≃ Fin (2*m) where
  toFun p := ⟨2*p.1.val+p.2.val,by have := p.1.isLt; have := p.2.isLt; omega⟩
  invFun i := (⟨i.val/2,by have := i.isLt; omega⟩,⟨i.val%2,by omega⟩)
  left_inv := by
    rintro ⟨i,j⟩
    apply Prod.ext
    · apply Fin.ext
      change (2*i.val+j.val)/2=i.val
      have := j.isLt; omega
    · apply Fin.ext
      change (2*i.val+j.val)%2=j.val
      have := j.isLt; omega
  right_inv := by
    intro i
    apply Fin.ext
    change 2*(i.val/2)+i.val%2=i.val
    omega

def pairLeft {m : ℕ} (i : Fin m) : Fin (2*m) := parityEquiv m (i,0)
def pairRight {m : ℕ} (i : Fin m) : Fin (2*m) := parityEquiv m (i,1)

theorem sum_even_pairs {m : ℕ} (u : Fin (2*m)→ℝ) :
    ∑ j,u j=∑ i:Fin m, (u (pairLeft i)+u (pairRight i)) := by
  rw [←Equiv.sum_comp (parityEquiv m) u, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two,pairLeft,pairRight]

theorem even_knots_pool {m : ℕ} (g w : Fin (2*m)→ℝ)
    (hg : Monotone g) (hn : ∀ i, 0≤g i)
    (hw : ∀ i, 0≤w i) (hm : ∑ i,w i=1) :
    ∃ X : Law m, ∀ j, stop X (g j)=∑ k,w k*max (g k) (g j) := by
  have mass : ∑ i : Fin m, (w (pairLeft i)+w (pairRight i))=1 :=
    (sum_even_pairs w).symm.trans hm
  obtain ⟨X,H⟩ := hinge_pair_array_pool (g ∘ pairLeft) (g ∘ pairRight)
      (w ∘ pairLeft) (w ∘ pairRight)
      (fun i => hn _) (fun i => hg (by change 2*i.val+0≤2*i.val+1; omega))
      (fun i => hw _) (fun i => hw _) mass
  refine ⟨X,fun j => ?_⟩
  rw [H]
  · exact (sum_even_pairs (fun k => w k*max (g k) (g j))).symm
  · intro i
    by_cases h : j≤pairLeft i
    · exact Or.inl (hg h)
    · right
      apply hg
      have h' : pairLeft i<j := lt_of_not_ge h
      change 2*i.val+0<j.val at h'
      change 2*i.val+1 ≤ j.val
      omega

/-- For an even panel of 2k nonnegative thresholds, k+1 support values
suffice, independently of the size of the original finite support. -/
theorem finite_law_even_panel {n k : ℕ} (X : Law n)
    (t : Fin (2*k)→ℝ) (tn : ∀ j,0≤t j) :
    ∃ Y : Law (k+1), stop Y 0=stop X 0 ∧ ∀ j,stop Y (t j)=stop X (t j) := by
  classical
  let s := Tuple.sort t
  let u : Fin (2*k)→ℝ := t ∘ s
  have hu : Monotone u := Tuple.monotone_sort t
  have un (i : Fin (2*k)) : 0≤u i := tn _
  let B := max (∑ i,u i) (∑ i,X.x i)
  have B0 : 0≤B := (Finset.sum_nonneg (fun i _ => un i)).trans (le_max_left _ _)
  have ub (i : Fin (2*k)) : u i≤B :=
    (Finset.single_le_sum (f:=u) (fun j _ => un j) (Finset.mem_univ i)).trans (le_max_left _ _)
  let g (i : Fin (2*k+2)) : ℝ :=
    if h : i.val=0 then 0 else if h' : i.val=2*k+1 then B else u ⟨i.val-1,by omega⟩
  have gn (i : Fin (2*k+2)) : 0≤g i := by
    unfold g
    split_ifs
    · exact le_rfl
    · exact B0
    · exact un _
  have gb (i : Fin (2*k+2)) : g i≤B := by
    unfold g
    split_ifs
    · exact B0
    · exact le_rfl
    · exact ub _
  have hg : Monotone g := by
    intro i j ij
    have ij' : i.val ≤ j.val := ij
    by_cases hi : i.val=0
    · have h : g i=0 := by simp only [g,dif_pos hi]
      rw [h]; exact gn j
    by_cases hj : j.val=2*k+1
    · have j0 : j.val≠0 := by omega
      have h : g j=B := by simp only [g,dif_neg j0,dif_pos hj]
      rw [h]; exact gb i
    have j0 : j.val≠0 := by omega
    have il : i.val≠2*k+1 := by have := j.isLt; omega
    simp only [g,dif_neg hi,dif_neg il,dif_neg j0,dif_neg hj]
    apply hu
    change i.val-1 ≤ j.val-1
    omega
  have g0 : g 0=0 := by simp [g]
  have gl : g (Fin.last (2*k+1))=B := by simp [g]
  have hx (i : Fin n) : X.x i≤g (Fin.last (2*k+1)) := by
    rw [gl]
    exact (Finset.single_le_sum (f:=X.x) (fun j _ => X.xp j) (Finset.mem_univ i)).trans (le_max_right _ _)
  obtain ⟨w,hw,wm,he⟩ := finite_law_on_knots X g hg g0 hx
  obtain ⟨Y,hY⟩ := even_knots_pool (m:=k+1) g w hg gn hw wm
  have hp (i : Fin (2*k+2)) : stop Y (g i)=stop X (g i) := (hY i).trans (he i)
  refine ⟨Y,by simpa only [g0] using hp 0,?_⟩
  intro j
  let i := s.symm j
  let r : Fin (2*k+2) := ⟨i.val+1,by have := i.isLt; omega⟩
  have rz : r.val≠0 := by dsimp [r]; omega
  have rl : r.val≠2*k+1 := by dsimp [r]; have := i.isLt; omega
  have hr : g r=t j := by
    simp only [g,dif_neg rz,dif_neg rl]
    have eq : (⟨r.val-1,by dsimp [r]; have := i.isLt; omega⟩ : Fin (2*k))=i := by
      apply Fin.ext <;> dsimp [r] <;> omega
    rw [eq]
    simp [u,i]
  simpa only [hr] using hp r

def sharpPanelSize (k : ℕ) : ℕ := (k+1)/2+1

/-- Sharp upper support size for a generic mean-plus-k-strike panel. -/
theorem finite_law_sharp_panel {n k : ℕ} (X : Law n)
    (t : Fin k→ℝ) (tn : ∀ j,0≤t j) :
    ∃ Y : Law (sharpPanelSize k), stop Y 0=stop X 0 ∧ ∀ j,stop Y (t j)=stop X (t j) := by
  let m := (k+1)/2
  have km : k≤2*m := by dsimp [m]; omega
  let u (i : Fin (2*m)) : ℝ := if h : i.val<k then t ⟨i.val,h⟩ else 0
  have un (i : Fin (2*m)) : 0≤u i := by
    unfold u; split_ifs
    · exact tn _
    · exact le_rfl
  obtain ⟨Y,M,H⟩ := finite_law_even_panel X u un
  refine ⟨Y,M,?_⟩
  intro j
  let r : Fin (2*m) := ⟨j.val,lt_of_lt_of_le j.isLt km⟩
  have hr : u r=t j := by simp [u,r,j.isLt]
  simpa only [hr] using H r

theorem integral_stage_sharp_panel_ae {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω→ℝ)
    (hy : Measurable Y) (iy : Integrable Y P) (py : ∀ᵐ y ∂P,0≤Y y)
    {k : ℕ} (t : Fin k→ℝ) (tn : ∀ j,0≤t j) :
    ∃ X : Law (sharpPanelSize k), mu X=integralStage P Y 0 ∧
      ∀ j, stop X (t j)=integralStage P Y (t j) := by
  obtain ⟨M,m,H⟩ := integral_stage_exact_linear_panel_ae P Y hy iy py t
  obtain ⟨X,e0,E⟩ := finite_law_sharp_panel M t tn
  rw [stop_zero_eq,stop_zero_eq] at e0
  exact ⟨X,e0.trans m,fun j => (E j).trans (H j)⟩

#print axioms parityEquiv
#print axioms sum_even_pairs
#print axioms even_knots_pool
#print axioms finite_law_even_panel
#print axioms finite_law_sharp_panel
#print axioms integral_stage_sharp_panel_ae
end
end OrderValue
