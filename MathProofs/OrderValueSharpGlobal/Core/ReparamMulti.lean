import MathProofs.OrderValueSharpGlobal.Core.MultiSlope
import MathProofs.OrderValueSharpGlobal.Core.ReparamPacket
namespace SharpIntervals
def reparamMultiEval (b ka kx ky kz kp k : MDBand) : MDBand :=
  let v7 := mmul b ka
  let v8 := mconst (rat 1 1)
  let v9 := msub v8 b
  let v10 := msub v8 v7
  let v11 := msub v8 ka
  let v12 := mmul b v11
  let v13 := mmul v7 kx
  let v14 := mmul v7 ky
  let v15 := mmul v7 kz
  let v16 := msub v8 kx
  let v17 := mmul v7 v16
  let v18 := mdiv v17 v9
  let v19 := minf v18 v8
  let v20 := mmul ka kx
  let v21 := minf v19 v20
  let v22 := mmul v21 kp
  let v23 := mmul v9 v22
  let v24 := madd v13 v23
  let v25 := msub v8 ky
  let v26 := mmul v7 v25
  let v27 := msub v8 kz
  let v28 := mmul v7 v27
  let v29 := msub kz kx
  let v30 := mmul v7 v29
  let v31 := msub v30 v23
  let v32 := mabs v31
  let v33 := msub ky kx
  let v34 := mmul v7 v33
  let v35 := mabs v34
  let v36 := mconst (rat 2 1)
  let v37 := msub v36 kx
  let v38 := msub v37 kz
  let v39 := mmul v7 v38
  let v40 := msub v39 v23
  let v41 := mconst (rat 1 2)
  let v42 := mmul v40 v41
  let v43 := msub v37 ky
  let v44 := mmul v7 v43
  let v45 := mmul v44 v41
  let v46 := msub v8 v22
  let v47 := mmul k v46
  let v48 := mmul v47 v41
  let v49 := msub v48 v22
  let v50 := madd v48 v22
  let v51 := msub b v14
  let v52 := msub v8 v15
  let v53 := madd v49 k
  let v54 := mmul v53 v51
  let v55 := mneg v54
  let v56 := mmul v49 v42
  let v57 := msub v32 v56
  let v58 := mmul v57 v51
  let v59 := madd v10 v42
  let v60 := mdiv v58 v59
  let v61 := msup v55 v60
  let v62 := mconst (rat 0 1)
  let v63 := msup v62 v61
  let v64 := mmul v50 v45
  let v65 := msub v35 v64
  let v66 := mmul v65 v52
  let v67 := madd v12 v45
  let v68 := mdiv v66 v67
  let v69 := mneg v50
  let v70 := mmul v69 v52
  let v71 := msup v70 v68
  let v72 := msup v62 v71
  let v73 := mmul v50 v9
  let v74 := madd v72 v73
  let v75 := msub v74 k
  let v76 := madd v50 k
  let v77 := mneg v76
  let v78 := mmul v77 v52
  let v79 := msup v78 v68
  let v80 := msup v62 v79
  let v81 := madd v80 v73
  let v82 := madd b v45
  let v83 := mmul k v82
  let v84 := msub v81 v83
  let v85 := minf v75 v84
  let v86 := madd v63 v85
  let v87 := mmul v76 v51
  let v88 := mneg v87
  let v89 := mmul v50 v42
  let v90 := msub v32 v89
  let v91 := mmul v90 v51
  let v92 := mdiv v91 v59
  let v93 := msup v88 v92
  let v94 := msup v62 v93
  let v95 := mmul v49 v45
  let v96 := msub v35 v95
  let v97 := mmul v96 v52
  let v98 := mdiv v97 v67
  let v99 := mneg v49
  let v100 := mmul v99 v52
  let v101 := msup v100 v98
  let v102 := msup v62 v101
  let v103 := mmul v49 v9
  let v104 := madd v102 v103
  let v105 := msub v104 k
  let v106 := mneg v53
  let v107 := mmul v106 v52
  let v108 := msup v107 v98
  let v109 := msup v62 v108
  let v110 := madd v109 v103
  let v111 := msub v110 v83
  let v112 := minf v105 v111
  let v113 := madd v94 v112
  let v114 := msup v86 v113
  let v115 := madd v36 v17
  let v116 := msub v115 v23
  let v117 := madd v116 v42
  let v118 := mmul k v117
  let v119 := msub v114 v118
  v119

set_option maxHeartbeats 20000000 in
theorem reparamMultiEval_proj (b ka kx ky kz kp k : MDBand) (i : Fin 6) :
    mproj (reparamMultiEval b ka kx ky kz kp k) i =
      reparamDualEval (mproj b i) (mproj ka i) (mproj kx i) (mproj ky i) (mproj kz i) (mproj kp i) (mproj k i) := by
  simp only [reparamMultiEval,reparamDualEval,mproj_add,mproj_sub,mproj_neg,mproj_mul,mproj_div,mproj_sup,mproj_inf,mproj_abs,mproj_const]

def reparamMultiBox (C : SixBox) : MDBand :=
  reparamMultiEval (mvar C.b 0) (mvar C.ka 1) (mvar C.kx 2) (mvar C.ky 3) (mvar C.kz 4) (mvar C.kp 5) (mconst centerK)
theorem reparamMultiBox_proj1 (C : SixBox) :
    mproj (reparamMultiBox C) 0 = reparamEval1 C := by
  unfold reparamMultiBox reparamEval1
  rw [reparamMultiEval_proj]
  simp only [mproj_var,mproj_const]
  rfl
theorem reparamMultiBox_proj2 (C : SixBox) :
    mproj (reparamMultiBox C) 1 = reparamEval2 C := by
  unfold reparamMultiBox reparamEval2
  rw [reparamMultiEval_proj]
  simp only [mproj_var,mproj_const]
  rfl
theorem reparamMultiBox_proj3 (C : SixBox) :
    mproj (reparamMultiBox C) 2 = reparamEval3 C := by
  unfold reparamMultiBox reparamEval3
  rw [reparamMultiEval_proj]
  simp only [mproj_var,mproj_const]
  rfl
theorem reparamMultiBox_proj4 (C : SixBox) :
    mproj (reparamMultiBox C) 3 = reparamEval4 C := by
  unfold reparamMultiBox reparamEval4
  rw [reparamMultiEval_proj]
  simp only [mproj_var,mproj_const]
  rfl
theorem reparamMultiBox_proj5 (C : SixBox) :
    mproj (reparamMultiBox C) 4 = reparamEval5 C := by
  unfold reparamMultiBox reparamEval5
  rw [reparamMultiEval_proj]
  simp only [mproj_var,mproj_const]
  rfl
theorem reparamMultiBox_proj6 (C : SixBox) :
    mproj (reparamMultiBox C) 5 = reparamEval6 C := by
  unfold reparamMultiBox reparamEval6
  rw [reparamMultiEval_proj]
  simp only [mproj_var,mproj_const]
  rfl
def reparamMultiMargin (C : SixBox) : B :=
  let D := reparamMultiBox C
  let a0 := (reparamEval0 C).v
  let a1 := add a0 (mul (sub C.b (centerMid C.b)) (D.d 0))
  let a2 := add a1 (mul (sub C.ka (centerMid C.ka)) (D.d 1))
  let a3 := add a2 (mul (sub C.kx (centerMid C.kx)) (D.d 2))
  let a4 := add a3 (mul (sub C.ky (centerMid C.ky)) (D.d 3))
  let a5 := add a4 (mul (sub C.kz (centerMid C.kz)) (D.d 4))
  let a6 := add a5 (mul (sub C.kp (centerMid C.kp)) (D.d 5))
  a6

def reparamMultiCheck (C : SixBox) : Bool := reparamGuard C && decide ((reparamMultiMargin C).hi ≤ 0)

theorem reparamMultiMargin_eq (C : SixBox) : reparamMultiMargin C = reparamMargin C := by
  unfold reparamMultiMargin reparamMargin
  dsimp only
  change _ = _
  have h1 := congrArg DBand.d (reparamMultiBox_proj1 C)
  change (reparamMultiBox C).d 0 = (reparamEval1 C).d at h1
  rw [h1]
  change _ = _
  have h2 := congrArg DBand.d (reparamMultiBox_proj2 C)
  change (reparamMultiBox C).d 1 = (reparamEval2 C).d at h2
  rw [h2]
  change _ = _
  have h3 := congrArg DBand.d (reparamMultiBox_proj3 C)
  change (reparamMultiBox C).d 2 = (reparamEval3 C).d at h3
  rw [h3]
  change _ = _
  have h4 := congrArg DBand.d (reparamMultiBox_proj4 C)
  change (reparamMultiBox C).d 3 = (reparamEval4 C).d at h4
  rw [h4]
  change _ = _
  have h5 := congrArg DBand.d (reparamMultiBox_proj5 C)
  change (reparamMultiBox C).d 4 = (reparamEval5 C).d at h5
  rw [h5]
  change _ = _
  have h6 := congrArg DBand.d (reparamMultiBox_proj6 C)
  change (reparamMultiBox C).d 5 = (reparamEval6 C).d at h6
  rw [h6]
theorem reparamMultiCheck_eq (C : SixBox) : reparamMultiCheck C = reparamCheck C := by
  simp only [reparamMultiCheck,reparamCheck,reparamMultiMargin_eq]

#print axioms reparamMultiEval_proj
#print axioms reparamMultiCheck_eq
end SharpIntervals
