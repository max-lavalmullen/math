import MathProofs.OrderValueSharpGlobal.Core.MultiSlope
import MathProofs.OrderValueSharpGlobal.Core.CenteredPacket
namespace SharpIntervals
def centerMultiEval (b ka kx ky kz kp k : MDBand) : MDBand :=
  let v7 := mmul b ka
  let v8 := mconst (rat 1 1)
  let v9 := msub v8 b
  let v10 := msub v8 v7
  let v11 := msub b v7
  let v12 := mmul v7 kx
  let v13 := mmul v7 ky
  let v14 := mmul v7 kz
  let v15 := msub v8 kx
  let v16 := mmul v7 v15
  let v17 := minf v16 v9
  let v18 := mmul ka kx
  let v19 := mmul v18 v9
  let v20 := minf v17 v19
  let v21 := mmul v20 kp
  let v22 := madd v12 v21
  let v23 := mdiv v21 v9
  let v24 := msub v8 ky
  let v25 := mmul v7 v24
  let v26 := msub v8 kz
  let v27 := mmul v7 v26
  let v28 := msub v14 v22
  let v29 := mabs v28
  let v30 := msub v13 v12
  let v31 := mabs v30
  let v32 := msub v7 v22
  let v33 := madd v32 v27
  let v34 := mconst (rat 1 2)
  let v35 := mmul v33 v34
  let v36 := madd v7 v25
  let v37 := msub v36 v12
  let v38 := mmul v37 v34
  let v39 := msub v8 v23
  let v40 := mmul k v39
  let v41 := mmul v40 v34
  let v42 := msub v41 v23
  let v43 := madd v41 v23
  let v44 := madd v11 v25
  let v45 := madd v9 v11
  let v46 := madd v45 v27
  let v47 := madd v42 k
  let v48 := mmul v47 v44
  let v49 := mneg v48
  let v50 := mmul v42 v35
  let v51 := msub v29 v50
  let v52 := mmul v51 v44
  let v53 := madd v10 v35
  let v54 := mdiv v52 v53
  let v55 := msup v49 v54
  let v56 := mconst (rat 0 1)
  let v57 := msup v56 v55
  let v58 := mmul v43 v38
  let v59 := msub v31 v58
  let v60 := mmul v59 v46
  let v61 := madd v11 v38
  let v62 := mdiv v60 v61
  let v63 := mneg v43
  let v64 := mmul v63 v46
  let v65 := msup v64 v62
  let v66 := msup v56 v65
  let v67 := mmul v43 v9
  let v68 := madd v66 v67
  let v69 := msub v68 k
  let v70 := madd v43 k
  let v71 := mneg v70
  let v72 := mmul v71 v46
  let v73 := msup v72 v62
  let v74 := msup v56 v73
  let v75 := madd v74 v67
  let v76 := madd b v38
  let v77 := mmul k v76
  let v78 := msub v75 v77
  let v79 := minf v69 v78
  let v80 := madd v57 v79
  let v81 := mmul v70 v44
  let v82 := mneg v81
  let v83 := mmul v43 v35
  let v84 := msub v29 v83
  let v85 := mmul v84 v44
  let v86 := mdiv v85 v53
  let v87 := msup v82 v86
  let v88 := msup v56 v87
  let v89 := mmul v42 v38
  let v90 := msub v31 v89
  let v91 := mmul v90 v46
  let v92 := mdiv v91 v61
  let v93 := mneg v42
  let v94 := mmul v93 v46
  let v95 := msup v94 v92
  let v96 := msup v56 v95
  let v97 := mmul v42 v9
  let v98 := madd v96 v97
  let v99 := msub v98 k
  let v100 := mneg v47
  let v101 := mmul v100 v46
  let v102 := msup v101 v92
  let v103 := msup v56 v102
  let v104 := madd v103 v97
  let v105 := msub v104 v77
  let v106 := minf v99 v105
  let v107 := madd v88 v106
  let v108 := msup v80 v107
  let v109 := mconst (rat 2 1)
  let v110 := madd v109 v7
  let v111 := msub v110 v22
  let v112 := madd v111 v35
  let v113 := mmul k v112
  let v114 := msub v108 v113
  v114


set_option maxHeartbeats 20000000 in
theorem centerMultiEval_proj (b ka kx ky kz kp k : MDBand) (i : Fin 6) :
    mproj (centerMultiEval b ka kx ky kz kp k) i =
      centerDualEval (mproj b i) (mproj ka i) (mproj kx i) (mproj ky i) (mproj kz i) (mproj kp i) (mproj k i) := by
  simp only [centerMultiEval,centerDualEval,mproj_add,mproj_sub,mproj_neg,mproj_mul,mproj_div,mproj_sup,mproj_inf,mproj_abs,mproj_const]

def centerMultiBox (C : SixBox) : MDBand :=
  centerMultiEval (mvar C.b 0) (mvar C.ka 1) (mvar C.kx 2) (mvar C.ky 3) (mvar C.kz 4) (mvar C.kp 5) (mconst centerK)
theorem centerMultiBox_proj1 (C : SixBox) :
    mproj (centerMultiBox C) 0 = centerEval1 C := by
  unfold centerMultiBox centerEval1
  rw [centerMultiEval_proj]
  simp only [mproj_var,mproj_const]
  rfl
theorem centerMultiBox_proj2 (C : SixBox) :
    mproj (centerMultiBox C) 1 = centerEval2 C := by
  unfold centerMultiBox centerEval2
  rw [centerMultiEval_proj]
  simp only [mproj_var,mproj_const]
  rfl
theorem centerMultiBox_proj3 (C : SixBox) :
    mproj (centerMultiBox C) 2 = centerEval3 C := by
  unfold centerMultiBox centerEval3
  rw [centerMultiEval_proj]
  simp only [mproj_var,mproj_const]
  rfl
theorem centerMultiBox_proj4 (C : SixBox) :
    mproj (centerMultiBox C) 3 = centerEval4 C := by
  unfold centerMultiBox centerEval4
  rw [centerMultiEval_proj]
  simp only [mproj_var,mproj_const]
  rfl
theorem centerMultiBox_proj5 (C : SixBox) :
    mproj (centerMultiBox C) 4 = centerEval5 C := by
  unfold centerMultiBox centerEval5
  rw [centerMultiEval_proj]
  simp only [mproj_var,mproj_const]
  rfl
theorem centerMultiBox_proj6 (C : SixBox) :
    mproj (centerMultiBox C) 5 = centerEval6 C := by
  unfold centerMultiBox centerEval6
  rw [centerMultiEval_proj]
  simp only [mproj_var,mproj_const]
  rfl
def multiMargin (C : SixBox) : B :=
  let D := centerMultiBox C
  let a0 := (centerEval0 C).v
  let a1 := add a0 (mul (sub C.b (centerMid C.b)) (D.d 0))
  let a2 := add a1 (mul (sub C.ka (centerMid C.ka)) (D.d 1))
  let a3 := add a2 (mul (sub C.kx (centerMid C.kx)) (D.d 2))
  let a4 := add a3 (mul (sub C.ky (centerMid C.ky)) (D.d 3))
  let a5 := add a4 (mul (sub C.kz (centerMid C.kz)) (D.d 4))
  let a6 := add a5 (mul (sub C.kp (centerMid C.kp)) (D.d 5))
  a6

def multiCheck (C : SixBox) : Bool := centerGuard C && decide ((multiMargin C).hi ≤ 0)

theorem multiMargin_eq (C : SixBox) : multiMargin C = centerMargin C := by
  unfold multiMargin centerMargin
  dsimp only
  change _ = _
  have h1 := congrArg DBand.d (centerMultiBox_proj1 C)
  change (centerMultiBox C).d 0 = (centerEval1 C).d at h1
  rw [h1]
  change _ = _
  have h2 := congrArg DBand.d (centerMultiBox_proj2 C)
  change (centerMultiBox C).d 1 = (centerEval2 C).d at h2
  rw [h2]
  change _ = _
  have h3 := congrArg DBand.d (centerMultiBox_proj3 C)
  change (centerMultiBox C).d 2 = (centerEval3 C).d at h3
  rw [h3]
  change _ = _
  have h4 := congrArg DBand.d (centerMultiBox_proj4 C)
  change (centerMultiBox C).d 3 = (centerEval4 C).d at h4
  rw [h4]
  change _ = _
  have h5 := congrArg DBand.d (centerMultiBox_proj5 C)
  change (centerMultiBox C).d 4 = (centerEval5 C).d at h5
  rw [h5]
  change _ = _
  have h6 := congrArg DBand.d (centerMultiBox_proj6 C)
  change (centerMultiBox C).d 5 = (centerEval6 C).d at h6
  rw [h6]
theorem multiCheck_eq (C : SixBox) : multiCheck C = centerCheck C := by
  simp only [multiCheck,centerCheck,multiMargin_eq]

#print axioms centerMultiEval_proj
#print axioms multiCheck_eq
end SharpIntervals
