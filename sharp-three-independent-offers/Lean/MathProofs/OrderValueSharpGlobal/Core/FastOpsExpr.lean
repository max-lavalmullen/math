import MathProofs.OrderValueSharpGlobal.Core.FastCenterGuard
import MathProofs.OrderValueSharpGlobal.Core.FastCenterOps
namespace SharpIntervals
def centerFastMultiEval (b ka kx ky kz kp k : MDBand) : MDBand :=
  let v7 := mmulFast b ka
  let v8 := mconst (rat 1 1)
  let v9 := msub v8 b
  let v10 := msub v8 v7
  let v11 := msub b v7
  let v12 := mmulFast v7 kx
  let v13 := mmulFast v7 ky
  let v14 := mmulFast v7 kz
  let v15 := msub v8 kx
  let v16 := mmulFast v7 v15
  let v17 := minf v16 v9
  let v18 := mmulFast ka kx
  let v19 := mmulFast v18 v9
  let v20 := minf v17 v19
  let v21 := mmulFast v20 kp
  let v22 := madd v12 v21
  let v23 := mdivFast v21 v9
  let v24 := msub v8 ky
  let v25 := mmulFast v7 v24
  let v26 := msub v8 kz
  let v27 := mmulFast v7 v26
  let v28 := msub v14 v22
  let v29 := mabs v28
  let v30 := msub v13 v12
  let v31 := mabs v30
  let v32 := msub v7 v22
  let v33 := madd v32 v27
  let v34 := mconst (rat 1 2)
  let v35 := mmulFast v33 v34
  let v36 := madd v7 v25
  let v37 := msub v36 v12
  let v38 := mmulFast v37 v34
  let v39 := msub v8 v23
  let v40 := mmulFast k v39
  let v41 := mmulFast v40 v34
  let v42 := msub v41 v23
  let v43 := madd v41 v23
  let v44 := madd v11 v25
  let v45 := madd v9 v11
  let v46 := madd v45 v27
  let v47 := madd v42 k
  let v48 := mmulFast v47 v44
  let v49 := mneg v48
  let v50 := mmulFast v42 v35
  let v51 := msub v29 v50
  let v52 := mmulFast v51 v44
  let v53 := madd v10 v35
  let v54 := mdivFast v52 v53
  let v55 := msup v49 v54
  let v56 := mconst (rat 0 1)
  let v57 := msup v56 v55
  let v58 := mmulFast v43 v38
  let v59 := msub v31 v58
  let v60 := mmulFast v59 v46
  let v61 := madd v11 v38
  let v62 := mdivFast v60 v61
  let v63 := mneg v43
  let v64 := mmulFast v63 v46
  let v65 := msup v64 v62
  let v66 := msup v56 v65
  let v67 := mmulFast v43 v9
  let v68 := madd v66 v67
  let v69 := msub v68 k
  let v70 := madd v43 k
  let v71 := mneg v70
  let v72 := mmulFast v71 v46
  let v73 := msup v72 v62
  let v74 := msup v56 v73
  let v75 := madd v74 v67
  let v76 := madd b v38
  let v77 := mmulFast k v76
  let v78 := msub v75 v77
  let v79 := minf v69 v78
  let v80 := madd v57 v79
  let v81 := mmulFast v70 v44
  let v82 := mneg v81
  let v83 := mmulFast v43 v35
  let v84 := msub v29 v83
  let v85 := mmulFast v84 v44
  let v86 := mdivFast v85 v53
  let v87 := msup v82 v86
  let v88 := msup v56 v87
  let v89 := mmulFast v42 v38
  let v90 := msub v31 v89
  let v91 := mmulFast v90 v46
  let v92 := mdivFast v91 v61
  let v93 := mneg v42
  let v94 := mmulFast v93 v46
  let v95 := msup v94 v92
  let v96 := msup v56 v95
  let v97 := mmulFast v42 v9
  let v98 := madd v96 v97
  let v99 := msub v98 k
  let v100 := mneg v47
  let v101 := mmulFast v100 v46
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
  let v113 := mmulFast k v112
  let v114 := msub v108 v113
  v114



theorem centerFastMultiEval_eq (b ka kx ky kz kp k : MDBand) :
    centerFastMultiEval b ka kx ky kz kp k = centerMultiEval b ka kx ky kz kp k := by
  simp only [centerFastMultiEval,centerMultiEval,mmulFast_eq,mdivFast_eq]

def fastMultiBox (C : SixBox) : MDBand :=
  centerFastMultiEval (mvar C.b 0) (mvar C.ka 1) (mvar C.kx 2)
    (mvar C.ky 3) (mvar C.kz 4) (mvar C.kp 5) (mconst centerK)
theorem fastMultiBox_eq (C : SixBox) : fastMultiBox C=centerMultiBox C := by
  simp only [fastMultiBox,centerMultiBox,centerFastMultiEval_eq]
def fastOpsMargin (C : SixBox) : B :=
  let D := fastMultiBox C
  let a0 := (centerEval0 C).v
  let a1 := add a0 (mulZeroFast (sub C.b (centerMid C.b)) (D.d 0))
  let a2 := add a1 (mulZeroFast (sub C.ka (centerMid C.ka)) (D.d 1))
  let a3 := add a2 (mulZeroFast (sub C.kx (centerMid C.kx)) (D.d 2))
  let a4 := add a3 (mulZeroFast (sub C.ky (centerMid C.ky)) (D.d 3))
  let a5 := add a4 (mulZeroFast (sub C.kz (centerMid C.kz)) (D.d 4))
  let a6 := add a5 (mulZeroFast (sub C.kp (centerMid C.kp)) (D.d 5))
  a6

def fastOpsCheck (C : SixBox) : Bool := centerGuard C && decide ((fastOpsMargin C).hi ≤ 0)


theorem fastOpsMargin_eq (C : SixBox) : fastOpsMargin C = multiMargin C := by
  simp only [fastOpsMargin,multiMargin,fastMultiBox_eq,mulZeroFast_eq]
theorem fastOpsCheck_eq (C : SixBox) : fastOpsCheck C = centerCheck C := by
  rw [fastOpsCheck,fastOpsMargin_eq]
  exact multiCheck_eq C

#print axioms centerFastMultiEval_eq
#print axioms fastOpsCheck_eq
end SharpIntervals
