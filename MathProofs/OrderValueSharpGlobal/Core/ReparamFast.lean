import MathProofs.OrderValueSharpGlobal.Core.FastCenterOps
import MathProofs.OrderValueSharpGlobal.Core.ReparamMulti
namespace SharpIntervals
def reparamFastMultiEval (b ka kx ky kz kp k : MDBand) : MDBand :=
  let v7 := mmulFast b ka
  let v8 := mconst (rat 1 1)
  let v9 := msub v8 b
  let v10 := msub v8 v7
  let v11 := msub v8 ka
  let v12 := mmulFast b v11
  let v13 := mmulFast v7 kx
  let v14 := mmulFast v7 ky
  let v15 := mmulFast v7 kz
  let v16 := msub v8 kx
  let v17 := mmulFast v7 v16
  let v18 := mdivFast v17 v9
  let v19 := minf v18 v8
  let v20 := mmulFast ka kx
  let v21 := minf v19 v20
  let v22 := mmulFast v21 kp
  let v23 := mmulFast v9 v22
  let v24 := madd v13 v23
  let v25 := msub v8 ky
  let v26 := mmulFast v7 v25
  let v27 := msub v8 kz
  let v28 := mmulFast v7 v27
  let v29 := msub kz kx
  let v30 := mmulFast v7 v29
  let v31 := msub v30 v23
  let v32 := mabs v31
  let v33 := msub ky kx
  let v34 := mmulFast v7 v33
  let v35 := mabs v34
  let v36 := mconst (rat 2 1)
  let v37 := msub v36 kx
  let v38 := msub v37 kz
  let v39 := mmulFast v7 v38
  let v40 := msub v39 v23
  let v41 := mconst (rat 1 2)
  let v42 := mmulFast v40 v41
  let v43 := msub v37 ky
  let v44 := mmulFast v7 v43
  let v45 := mmulFast v44 v41
  let v46 := msub v8 v22
  let v47 := mmulFast k v46
  let v48 := mmulFast v47 v41
  let v49 := msub v48 v22
  let v50 := madd v48 v22
  let v51 := msub b v14
  let v52 := msub v8 v15
  let v53 := madd v49 k
  let v54 := mmulFast v53 v51
  let v55 := mneg v54
  let v56 := mmulFast v49 v42
  let v57 := msub v32 v56
  let v58 := mmulFast v57 v51
  let v59 := madd v10 v42
  let v60 := mdivFast v58 v59
  let v61 := msup v55 v60
  let v62 := mconst (rat 0 1)
  let v63 := msup v62 v61
  let v64 := mmulFast v50 v45
  let v65 := msub v35 v64
  let v66 := mmulFast v65 v52
  let v67 := madd v12 v45
  let v68 := mdivFast v66 v67
  let v69 := mneg v50
  let v70 := mmulFast v69 v52
  let v71 := msup v70 v68
  let v72 := msup v62 v71
  let v73 := mmulFast v50 v9
  let v74 := madd v72 v73
  let v75 := msub v74 k
  let v76 := madd v50 k
  let v77 := mneg v76
  let v78 := mmulFast v77 v52
  let v79 := msup v78 v68
  let v80 := msup v62 v79
  let v81 := madd v80 v73
  let v82 := madd b v45
  let v83 := mmulFast k v82
  let v84 := msub v81 v83
  let v85 := minf v75 v84
  let v86 := madd v63 v85
  let v87 := mmulFast v76 v51
  let v88 := mneg v87
  let v89 := mmulFast v50 v42
  let v90 := msub v32 v89
  let v91 := mmulFast v90 v51
  let v92 := mdivFast v91 v59
  let v93 := msup v88 v92
  let v94 := msup v62 v93
  let v95 := mmulFast v49 v45
  let v96 := msub v35 v95
  let v97 := mmulFast v96 v52
  let v98 := mdivFast v97 v67
  let v99 := mneg v49
  let v100 := mmulFast v99 v52
  let v101 := msup v100 v98
  let v102 := msup v62 v101
  let v103 := mmulFast v49 v9
  let v104 := madd v102 v103
  let v105 := msub v104 k
  let v106 := mneg v53
  let v107 := mmulFast v106 v52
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
  let v118 := mmulFast k v117
  let v119 := msub v114 v118
  v119

theorem reparamFastMultiEval_eq (b ka kx ky kz kp k : MDBand) :
    reparamFastMultiEval b ka kx ky kz kp k = reparamMultiEval b ka kx ky kz kp k := by
  simp only [reparamFastMultiEval,reparamMultiEval,mmulFast_eq,mdivFast_eq]

def reparamFastBox (C : SixBox) : MDBand :=
  reparamFastMultiEval (mvar C.b 0) (mvar C.ka 1) (mvar C.kx 2)
    (mvar C.ky 3) (mvar C.kz 4) (mvar C.kp 5) (mconst centerK)
theorem reparamFastBox_eq (C : SixBox) : reparamFastBox C=reparamMultiBox C := by
  simp only [reparamFastBox,reparamMultiBox,reparamFastMultiEval_eq]
def reparamFastMargin (C : SixBox) : B :=
  let D := reparamFastBox C
  let a0 := (reparamEval0 C).v
  let a1 := add a0 (mulZeroFast (sub C.b (centerMid C.b)) (D.d 0))
  let a2 := add a1 (mulZeroFast (sub C.ka (centerMid C.ka)) (D.d 1))
  let a3 := add a2 (mulZeroFast (sub C.kx (centerMid C.kx)) (D.d 2))
  let a4 := add a3 (mulZeroFast (sub C.ky (centerMid C.ky)) (D.d 3))
  let a5 := add a4 (mulZeroFast (sub C.kz (centerMid C.kz)) (D.d 4))
  let a6 := add a5 (mulZeroFast (sub C.kp (centerMid C.kp)) (D.d 5))
  a6

def reparamFastCheck (C : SixBox) : Bool := reparamGuard C && decide ((reparamFastMargin C).hi ≤ 0)


theorem reparamFastMargin_eq (C : SixBox) : reparamFastMargin C = reparamMultiMargin C := by
  simp only [reparamFastMargin,reparamMultiMargin,reparamFastBox_eq,mulZeroFast_eq]
theorem reparamFastCheck_eq (C : SixBox) : reparamFastCheck C = reparamCheck C := by
  rw [reparamFastCheck,reparamFastMargin_eq]
  exact reparamMultiCheck_eq C

#print axioms reparamFastMultiEval_eq
#print axioms reparamFastCheck_eq
end SharpIntervals
