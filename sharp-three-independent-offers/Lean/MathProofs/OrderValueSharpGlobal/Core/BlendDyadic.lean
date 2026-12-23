import MathProofs.OrderValueSharpGlobal.Core.SharpSlopes
import MathProofs.OrderValueSharpGlobal.Core.SimpleBase
namespace SharpIntervals
open OrderValue
def sdiv (a b : Sl) : Sl := smul a (sinv b)
theorem sdiv_sound {a b : Sl} {h x y X Y : ℝ}
    (ha : Satisfies a h x y) (hb : Satisfies b h X Y)
    (hl : 0 < b.l.lo) (hr : 0 < b.r.lo) :
    Satisfies (sdiv a b) h (x/X) (y/Y) := by
  simpa only [sdiv,div_eq_mul_inv] using smul_sound ha (sinv_sound hb hl hr)

noncomputable def blendExact (a b k p w y z d : ℝ) : ℝ :=
  let v8 := b * p
  let v9 := v8 + w
  let v10 := b * z
  let v11 := v10 / a
  let v12 := v11 + d
  let v14 := (((1 : ℤ) : ℝ)/((1 : ℤ) : ℝ)) - b
  let v15 := w / v14
  let v16 := p - v15
  let v17 := a - p
  let v18 := v17 - z
  let v19 := v17 + z
  let v21 := v19 / (((2 : ℤ) : ℝ)/((1 : ℤ) : ℝ))
  let v22 := (((1 : ℤ) : ℝ)/((1 : ℤ) : ℝ)) - v16
  let v23 := k * v22
  let v24 := v23 / (((2 : ℤ) : ℝ)/((1 : ℤ) : ℝ))
  let v25 := v24 - v16
  let v26 := v25 * v21
  let v27 := v18 - v26
  let v28 := b - a
  let v29 := v28 + y
  let v30 := v27 * v29
  let v31 := (((1 : ℤ) : ℝ)/((1 : ℤ) : ℝ)) - a
  let v32 := v31 + v21
  let v33 := v30 / v32
  let v34 := (((2 : ℤ) : ℝ)/((1 : ℤ) : ℝ)) + a
  let v35 := v34 - p
  let v36 := v35 + v21
  let v37 := k * v36
  let v38 := v33 - v37
  let v39 := v25 * v12
  let v40 := v38 - v39
  let v41 := a - y
  let v42 := v41 - v9
  let v43 := a + y
  let v44 := v43 - v9
  let v45 := v44 / (((2 : ℤ) : ℝ)/((1 : ℤ) : ℝ))
  let v46 := z / a
  let v47 := (((1 : ℤ) : ℝ)/((1 : ℤ) : ℝ)) - v46
  let v48 := d / v28
  let v49 := v47 - v48
  let v50 := v42 * v49
  let v51 := v50 - k
  let v52 := (((2 : ℤ) : ℝ)/((1 : ℤ) : ℝ)) * y
  let v53 := v52 / v45
  let v54 := (((2 : ℤ) : ℝ)/((1 : ℤ) : ℝ)) - v53
  let v55 := v14 + v12
  let v56 := v54 * v55
  let v57 := b + v45
  let v58 := k * v57
  let v59 := v56 - v58
  let v60 := k * a
  let v62 := v60 / (((4 : ℤ) : ℝ)/((1 : ℤ) : ℝ))
  let v63 := a - v62
  let v64 := a / (((2 : ℤ) : ℝ)/((1 : ℤ) : ℝ))
  let v65 := v31 + v64
  let v66 := v63 / v65
  let v67 := (((2 : ℤ) : ℝ)/((1 : ℤ) : ℝ)) + k
  let v68 := v66 / v67
  let v69 := (((1 : ℤ) : ℝ)/((1 : ℤ) : ℝ)) - v68
  let v70 := v69 * v51
  let v71 := v40 + v70
  let v72 := (((1 : ℤ) : ℝ)/((1 : ℤ) : ℝ)) - v69
  let v73 := v72 * v59
  let v74 := v71 + v73
  v74

def blendEval (a b k p w y z d : Sl) : Sl :=
  let v8 := smul b p
  let v9 := sadd v8 w
  let v10 := smul b z
  let v11 := sdiv v10 a
  let v12 := sadd v11 d
  let v13 := ofConst (rat 1 1)
  let v14 := ssub v13 b
  let v15 := sdiv w v14
  let v16 := ssub p v15
  let v17 := ssub a p
  let v18 := ssub v17 z
  let v19 := sadd v17 z
  let v20 := ofConst (rat 2 1)
  let v21 := sdiv v19 v20
  let v22 := ssub v13 v16
  let v23 := smul k v22
  let v24 := sdiv v23 v20
  let v25 := ssub v24 v16
  let v26 := smul v25 v21
  let v27 := ssub v18 v26
  let v28 := ssub b a
  let v29 := sadd v28 y
  let v30 := smul v27 v29
  let v31 := ssub v13 a
  let v32 := sadd v31 v21
  let v33 := sdiv v30 v32
  let v34 := sadd v20 a
  let v35 := ssub v34 p
  let v36 := sadd v35 v21
  let v37 := smul k v36
  let v38 := ssub v33 v37
  let v39 := smul v25 v12
  let v40 := ssub v38 v39
  let v41 := ssub a y
  let v42 := ssub v41 v9
  let v43 := sadd a y
  let v44 := ssub v43 v9
  let v45 := sdiv v44 v20
  let v46 := sdiv z a
  let v47 := ssub v13 v46
  let v48 := sdiv d v28
  let v49 := ssub v47 v48
  let v50 := smul v42 v49
  let v51 := ssub v50 k
  let v52 := smul v20 y
  let v53 := sdiv v52 v45
  let v54 := ssub v20 v53
  let v55 := sadd v14 v12
  let v56 := smul v54 v55
  let v57 := sadd b v45
  let v58 := smul k v57
  let v59 := ssub v56 v58
  let v60 := smul k a
  let v61 := ofConst (rat 4 1)
  let v62 := sdiv v60 v61
  let v63 := ssub a v62
  let v64 := sdiv a v20
  let v65 := sadd v31 v64
  let v66 := sdiv v63 v65
  let v67 := sadd v20 k
  let v68 := sdiv v66 v67
  let v69 := ssub v13 v68
  let v70 := smul v69 v51
  let v71 := sadd v40 v70
  let v72 := ssub v13 v69
  let v73 := smul v72 v59
  let v74 := sadd v71 v73
  v74

def blendGuards (a b k p w y z d : Sl) : Prop :=
  let v8 := smul b p
  let v9 := sadd v8 w
  let v10 := smul b z
  let v11 := sdiv v10 a
  let v12 := sadd v11 d
  let v13 := ofConst (rat 1 1)
  let v14 := ssub v13 b
  let v15 := sdiv w v14
  let v16 := ssub p v15
  let v17 := ssub a p
  let v18 := ssub v17 z
  let v19 := sadd v17 z
  let v20 := ofConst (rat 2 1)
  let v21 := sdiv v19 v20
  let v22 := ssub v13 v16
  let v23 := smul k v22
  let v24 := sdiv v23 v20
  let v25 := ssub v24 v16
  let v26 := smul v25 v21
  let v27 := ssub v18 v26
  let v28 := ssub b a
  let v29 := sadd v28 y
  let v30 := smul v27 v29
  let v31 := ssub v13 a
  let v32 := sadd v31 v21
  let v33 := sdiv v30 v32
  let v34 := sadd v20 a
  let v35 := ssub v34 p
  let v36 := sadd v35 v21
  let v37 := smul k v36
  let v38 := ssub v33 v37
  let v39 := smul v25 v12
  let v40 := ssub v38 v39
  let v41 := ssub a y
  let v42 := ssub v41 v9
  let v43 := sadd a y
  let v44 := ssub v43 v9
  let v45 := sdiv v44 v20
  let v46 := sdiv z a
  let v47 := ssub v13 v46
  let v48 := sdiv d v28
  let v49 := ssub v47 v48
  let v50 := smul v42 v49
  let v51 := ssub v50 k
  let v52 := smul v20 y
  let v53 := sdiv v52 v45
  let v54 := ssub v20 v53
  let v55 := sadd v14 v12
  let v56 := smul v54 v55
  let v57 := sadd b v45
  let v58 := smul k v57
  let v59 := ssub v56 v58
  let v60 := smul k a
  let v61 := ofConst (rat 4 1)
  let v62 := sdiv v60 v61
  let v63 := ssub a v62
  let v64 := sdiv a v20
  let v65 := sadd v31 v64
  let v66 := sdiv v63 v65
  let v67 := sadd v20 k
  let v68 := sdiv v66 v67
  let v69 := ssub v13 v68
  let v70 := smul v69 v51
  let v71 := sadd v40 v70
  let v72 := ssub v13 v69
  let v73 := smul v72 v59
  let v74 := sadd v71 v73
  0 < a.l.lo ∧ 0 < a.r.lo ∧ 0 < v14.l.lo ∧ 0 < v14.r.lo ∧ 0 < v20.l.lo ∧ 0 < v20.r.lo ∧ 0 < v32.l.lo ∧ 0 < v32.r.lo ∧ 0 < v28.l.lo ∧ 0 < v28.r.lo ∧ 0 < v45.l.lo ∧ 0 < v45.r.lo ∧ 0 < v61.l.lo ∧ 0 < v61.r.lo ∧ 0 < v65.l.lo ∧ 0 < v65.r.lo ∧ 0 < v67.l.lo ∧ 0 < v67.r.lo

def blendGood (a b k p w y z d : Sl) : Bool :=
  let v8 := smul b p
  let v9 := sadd v8 w
  let v10 := smul b z
  let v11 := sdiv v10 a
  let v12 := sadd v11 d
  let v13 := ofConst (rat 1 1)
  let v14 := ssub v13 b
  let v15 := sdiv w v14
  let v16 := ssub p v15
  let v17 := ssub a p
  let v18 := ssub v17 z
  let v19 := sadd v17 z
  let v20 := ofConst (rat 2 1)
  let v21 := sdiv v19 v20
  let v22 := ssub v13 v16
  let v23 := smul k v22
  let v24 := sdiv v23 v20
  let v25 := ssub v24 v16
  let v26 := smul v25 v21
  let v27 := ssub v18 v26
  let v28 := ssub b a
  let v29 := sadd v28 y
  let v30 := smul v27 v29
  let v31 := ssub v13 a
  let v32 := sadd v31 v21
  let v33 := sdiv v30 v32
  let v34 := sadd v20 a
  let v35 := ssub v34 p
  let v36 := sadd v35 v21
  let v37 := smul k v36
  let v38 := ssub v33 v37
  let v39 := smul v25 v12
  let v40 := ssub v38 v39
  let v41 := ssub a y
  let v42 := ssub v41 v9
  let v43 := sadd a y
  let v44 := ssub v43 v9
  let v45 := sdiv v44 v20
  let v46 := sdiv z a
  let v47 := ssub v13 v46
  let v48 := sdiv d v28
  let v49 := ssub v47 v48
  let v50 := smul v42 v49
  let v51 := ssub v50 k
  let v52 := smul v20 y
  let v53 := sdiv v52 v45
  let v54 := ssub v20 v53
  let v55 := sadd v14 v12
  let v56 := smul v54 v55
  let v57 := sadd b v45
  let v58 := smul k v57
  let v59 := ssub v56 v58
  let v60 := smul k a
  let v61 := ofConst (rat 4 1)
  let v62 := sdiv v60 v61
  let v63 := ssub a v62
  let v64 := sdiv a v20
  let v65 := sadd v31 v64
  let v66 := sdiv v63 v65
  let v67 := sadd v20 k
  let v68 := sdiv v66 v67
  let v69 := ssub v13 v68
  let v70 := smul v69 v51
  let v71 := sadd v40 v70
  let v72 := ssub v13 v69
  let v73 := smul v72 v59
  let v74 := sadd v71 v73
  decide (0 < a.l.lo) && decide (0 < a.r.lo) && decide (0 < v14.l.lo) && decide (0 < v14.r.lo) && decide (0 < v20.l.lo) && decide (0 < v20.r.lo) && decide (0 < v32.l.lo) && decide (0 < v32.r.lo) && decide (0 < v28.l.lo) && decide (0 < v28.r.lo) && decide (0 < v45.l.lo) && decide (0 < v45.r.lo) && decide (0 < v61.l.lo) && decide (0 < v61.r.lo) && decide (0 < v65.l.lo) && decide (0 < v65.r.lo) && decide (0 < v67.l.lo) && decide (0 < v67.r.lo)

theorem blendGood_spec (a b k p w y z d : Sl) : blendGood a b k p w y z d = true ↔ blendGuards a b k p w y z d := by
  simp only [blendGood,blendGuards,Bool.and_eq_true,decide_eq_true_eq, and_assoc]
theorem blendEval_sound {a b k p w y z d : Sl} {h aL bL kL pL wL yL zL dL aR bR kR pR wR yR zR dR : ℝ}
    (h_a : Satisfies a h aL aR)
    (h_b : Satisfies b h bL bR)
    (h_k : Satisfies k h kL kR)
    (h_p : Satisfies p h pL pR)
    (h_w : Satisfies w h wL wR)
    (h_y : Satisfies y h yL yR)
    (h_z : Satisfies z h zL zR)
    (h_d : Satisfies d h dL dR)
    (G : blendGuards a b k p w y z d) :
    Satisfies (blendEval a b k p w y z d) h (blendExact aL bL kL pL wL yL zL dL) (blendExact aR bR kR pR wR yR zR dR) := by
  unfold blendGuards at G
  rcases G with ⟨gl_a,gr_a,gl_v14,gr_v14,gl_v20,gr_v20,gl_v32,gr_v32,gl_v28,gr_v28,gl_v45,gr_v45,gl_v61,gr_v61,gl_v65,gr_v65,gl_v67,gr_v67⟩
  have h_v8 := smul_sound h_b h_p
  have h_v9 := sadd_sound h_v8 h_w
  have h_v10 := smul_sound h_b h_z
  have h_v11 := sdiv_sound h_v10 h_a (gl_a) (gr_a)
  have h_v12 := sadd_sound h_v11 h_d
  have h_v13 := ofConst_sound (h := h) (contains_rat 1 1 (by decide))
  have h_v14 := ssub_sound h_v13 h_b
  have h_v15 := sdiv_sound h_w h_v14 (gl_v14) (gr_v14)
  have h_v16 := ssub_sound h_p h_v15
  have h_v17 := ssub_sound h_a h_p
  have h_v18 := ssub_sound h_v17 h_z
  have h_v19 := sadd_sound h_v17 h_z
  have h_v20 := ofConst_sound (h := h) (contains_rat 2 1 (by decide))
  have h_v21 := sdiv_sound h_v19 h_v20 (gl_v20) (gr_v20)
  have h_v22 := ssub_sound h_v13 h_v16
  have h_v23 := smul_sound h_k h_v22
  have h_v24 := sdiv_sound h_v23 h_v20 (gl_v20) (gr_v20)
  have h_v25 := ssub_sound h_v24 h_v16
  have h_v26 := smul_sound h_v25 h_v21
  have h_v27 := ssub_sound h_v18 h_v26
  have h_v28 := ssub_sound h_b h_a
  have h_v29 := sadd_sound h_v28 h_y
  have h_v30 := smul_sound h_v27 h_v29
  have h_v31 := ssub_sound h_v13 h_a
  have h_v32 := sadd_sound h_v31 h_v21
  have h_v33 := sdiv_sound h_v30 h_v32 (gl_v32) (gr_v32)
  have h_v34 := sadd_sound h_v20 h_a
  have h_v35 := ssub_sound h_v34 h_p
  have h_v36 := sadd_sound h_v35 h_v21
  have h_v37 := smul_sound h_k h_v36
  have h_v38 := ssub_sound h_v33 h_v37
  have h_v39 := smul_sound h_v25 h_v12
  have h_v40 := ssub_sound h_v38 h_v39
  have h_v41 := ssub_sound h_a h_y
  have h_v42 := ssub_sound h_v41 h_v9
  have h_v43 := sadd_sound h_a h_y
  have h_v44 := ssub_sound h_v43 h_v9
  have h_v45 := sdiv_sound h_v44 h_v20 (gl_v20) (gr_v20)
  have h_v46 := sdiv_sound h_z h_a (gl_a) (gr_a)
  have h_v47 := ssub_sound h_v13 h_v46
  have h_v48 := sdiv_sound h_d h_v28 (gl_v28) (gr_v28)
  have h_v49 := ssub_sound h_v47 h_v48
  have h_v50 := smul_sound h_v42 h_v49
  have h_v51 := ssub_sound h_v50 h_k
  have h_v52 := smul_sound h_v20 h_y
  have h_v53 := sdiv_sound h_v52 h_v45 (gl_v45) (gr_v45)
  have h_v54 := ssub_sound h_v20 h_v53
  have h_v55 := sadd_sound h_v14 h_v12
  have h_v56 := smul_sound h_v54 h_v55
  have h_v57 := sadd_sound h_b h_v45
  have h_v58 := smul_sound h_k h_v57
  have h_v59 := ssub_sound h_v56 h_v58
  have h_v60 := smul_sound h_k h_a
  have h_v61 := ofConst_sound (h := h) (contains_rat 4 1 (by decide))
  have h_v62 := sdiv_sound h_v60 h_v61 (gl_v61) (gr_v61)
  have h_v63 := ssub_sound h_a h_v62
  have h_v64 := sdiv_sound h_a h_v20 (gl_v20) (gr_v20)
  have h_v65 := sadd_sound h_v31 h_v64
  have h_v66 := sdiv_sound h_v63 h_v65 (gl_v65) (gr_v65)
  have h_v67 := sadd_sound h_v20 h_k
  have h_v68 := sdiv_sound h_v66 h_v67 (gl_v67) (gr_v67)
  have h_v69 := ssub_sound h_v13 h_v68
  have h_v70 := smul_sound h_v69 h_v51
  have h_v71 := sadd_sound h_v40 h_v70
  have h_v72 := ssub_sound h_v13 h_v69
  have h_v73 := smul_sound h_v72 h_v59
  have h_v74 := sadd_sound h_v71 h_v73
  exact h_v74

#print axioms blendEval_sound
end SharpIntervals
