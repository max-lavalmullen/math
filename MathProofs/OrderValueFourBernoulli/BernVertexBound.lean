import MathProofs.OrderValueFourBernoulli.BernVertexExpr
namespace OrderValue
noncomputable section

def VertexBox (lo hi x : Fin 4→ℝ) : Prop := ∀ i, lo i≤x i ∧ x i≤hi i

def IsVertex (lo hi x : Fin 4→ℝ) : Prop := ∀ i,x i=lo i ∨ x i=hi i

theorem vertexBox_update {lo hi x : Fin 4→ℝ} (hx : VertexBox lo hi x) (j : Fin 4)
    {v : ℝ} (hv : lo j≤v ∧ v≤hi j) : VertexBox lo hi (Function.update x j v) := by
  intro i
  by_cases h : i=j
  · subst i; simpa using hv
  · simpa [Function.update_of_ne h] using hx i

/-- A function that lies below the maximum of each coordinate's endpoint
values lies below the maximum over the vertices of a rectangular box. -/
theorem vertexBox_quasiconvex_bound (g : (Fin 4→ℝ)→ℝ) (lo hi : Fin 4→ℝ)
  (hstep : ∀ x, VertexBox lo hi x → ∀ j,
    g x≤max (g (Function.update x j (lo j))) (g (Function.update x j (hi j))))
  (hvert : ∀ x, IsVertex lo hi x → g x≤0) :
  ∀ x, VertexBox lo hi x → g x≤0 := by
  have P (s : Finset (Fin 4)) : ∀ x, VertexBox lo hi x →
      (∀ j∉s, x j=lo j ∨ x j=hi j) → g x≤0 := by
    induction s using Finset.induction_on with
    | empty =>
      intro x _ hx
      exact hvert x (fun j => hx j (by simp))
    | @insert j s hj ih =>
      intro x hx hV
      have L := ih (Function.update x j (lo j))
        (vertexBox_update hx j ⟨le_rfl,(hx j).1.trans (hx j).2⟩) (by
          intro i hiS
          by_cases h : i=j
          · subst i; simp
          · have hnot : i∉insert j s := by simp [h,hiS]
            simpa [Function.update_of_ne h] using hV i hnot)
      have R := ih (Function.update x j (hi j))
        (vertexBox_update hx j ⟨(hx j).1.trans (hx j).2,le_rfl⟩) (by
          intro i hiS
          by_cases h : i=j
          · subst i; simp
          · have hnot : i∉insert j s := by simp [h,hiS]
            simpa [Function.update_of_ne h] using hV i hnot)
      exact (hstep x hx j).trans (max_le L R)
  intro x hx
  exact P Finset.univ x hx (by simp)

theorem vertexBox_mix (lo hi x : Fin 4→ℝ) (hx : VertexBox lo hi x) (j : Fin 4) :
  ∃ w : ℝ, 0≤w ∧ w≤1 ∧ x j=bernMix w (lo j) (hi j) := by
  by_cases E : hi j=lo j
  · refine ⟨0,le_rfl,by norm_num,?_⟩
    unfold bernMix
    rw [E]
    linarith only [(hx j).1,(hx j).2,E]
  · have H : 0<hi j-lo j := sub_pos.2 (lt_of_le_of_ne ((hx j).1.trans (hx j).2) (Ne.symm E))
    let w:=(x j-lo j)/(hi j-lo j)
    have w0 : 0≤w := div_nonneg (sub_nonneg.2 (hx j).1) H.le
    have w1 : w≤1 := (div_le_one H).2 (sub_le_sub_right (hx j).2 _)
    have M : w*(hi j-lo j)=x j-lo j := div_mul_cancel₀ _ H.ne'
    refine ⟨w,w0,w1,?_⟩
    unfold bernMix
    nlinarith only [M]

/-- At every corner a fixed hidden policy is at least c times the revealed
value. Separately affine/convex interpolation proves the same on the box. -/
theorem bern_vertex_cover (H R : BernExpr) (hH : H.valid=true) (hR : R.valid=true)
  (P : Nat→Bool) (c : ℝ) (hc : 0≤c) (lo hi : Fin 4→ℝ)
  (lo0 : ∀ i,0≤lo i) (hi1 : ∀ i,hi i≤1)
  (hvert : ∀ x, IsVertex lo hi x →
    c*R.eval x (fun _=>none)≤H.eval x (fun k=>some (P k))) :
  ∀ x, VertexBox lo hi x →
    c*R.eval x (fun _=>none)≤H.eval x (fun _=>none) := by
  let g (x : Fin 4→ℝ):=c*R.eval x (fun _=>none)-H.eval x (fun k=>some (P k))
  have gstep (x : Fin 4→ℝ) (hx : VertexBox lo hi x) (j : Fin 4) :
      g x≤max (g (Function.update x j (lo j))) (g (Function.update x j (hi j))) := by
    obtain ⟨w,w0,w1,hxj⟩ := vertexBox_mix lo hi x hx j
    have hX : Function.update x j (bernMix w (lo j) (hi j))=x := by
      funext i; by_cases h : i=j
      · subst i; simp [←hxj]
      · simp [Function.update_of_ne h]
    have v1 : ∀ i,x i≤1 := fun i=>(hx i).2.trans (hi1 i)
    have Hr := R.maxPolicy_mix hR x v1 j (lo j) (hi j) w w0 w1
    have Hh := H.fixedPolicy_mix P hH x j (lo j) (hi j) w
    rw [hX] at Hr Hh
    have A : g x≤bernMix w (g (Function.update x j (lo j))) (g (Function.update x j (hi j))) := by
      have U := mul_le_mul_of_nonneg_left Hr hc
      unfold g bernMix at *
      linarith only [U,Hh]
    have B := bernMix_mono (le_max_left (g (Function.update x j (lo j))) (g (Function.update x j (hi j))))
      (le_max_right (g (Function.update x j (lo j))) (g (Function.update x j (hi j)))) w0 w1
    have E (a : ℝ) : bernMix w a a=a := by unfold bernMix; ring
    exact A.trans (by rwa [E] at B)
  have V (x : Fin 4→ℝ) (hx : IsVertex lo hi x) : g x≤0 := sub_nonpos.2 (hvert x hx)
  intro x hx
  have hl := vertexBox_quasiconvex_bound g lo hi gstep V x hx
  exact (sub_nonpos.1 hl).trans (H.fixedPolicy_le x P (fun i=>(hx i).2.trans (hi1 i)))

#print axioms vertexBox_quasiconvex_bound
#print axioms bern_vertex_cover
end
end OrderValue
