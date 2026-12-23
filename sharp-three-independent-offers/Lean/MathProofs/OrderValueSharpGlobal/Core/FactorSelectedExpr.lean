import MathProofs.OrderValueSharpGlobal.Core.DualSelectedFastExpr
namespace SharpIntervals
open OrderValue
noncomputable def factorCoreReal (choice : Nat) (μ lvl E δ d s α K : ℝ) : ℝ :=
  if choice=0 then α*E+max 0 (d-α*δ)*s-K*(lvl+δ)
  else if choice=1 then α*E+max 0 (d-α*δ)*s-K*μ
  else (max 0 (d-α*δ)+K*δ)*s+(α-K)*E-K*(lvl+δ)

def factorCoreEval (choice : Nat) (μ lvl E δ d s α K : DBand) : DBand :=
  if choice=0 then dsub (dgain α E d δ s) (dmulZ K (dadd lvl δ))
  else if choice=1 then dsub (dgain α E d δ s) (dmulZ K μ)
  else dsub (dadd (dmulZ (dadd (dsup (dconst kZero) (dsub d (dmulZ α δ))) (dmulZ K δ)) s)
           (dmulZ (dsub α K) E)) (dmulZ K (dadd lvl δ))

theorem factorCore_good (choice : Nat)
    {μ lvl E δ d s α K : DBand} {h μL μR lvlL lvlR EL ER δL δR dL dR sL sR αL αR KL KR : ℝ}
    (M : DGood μ h μL μR) (V : DGood lvl h lvlL lvlR) (E0 : DGood E h EL ER)
    (T : DGood δ h δL δR) (D : DGood d h dL dR) (S : DGood s h sL sR)
    (A : DGood α h αL αR) (K0 : DGood K h KL KR) :
    DGood (factorCoreEval choice μ lvl E δ d s α K) h
      (factorCoreReal choice μL lvlL EL δL dL sL αL KL)
      (factorCoreReal choice μR lvlR ER δR dR sR αR KR) := by
  by_cases e : choice=0
  · simp only [factorCoreEval,factorCoreReal,e,if_true]
    exact dsub_good (dgain_good A E0 D T S) (dmulZ_good K0 (dadd_good V T))
  · by_cases f : choice=1
    · simp only [factorCoreEval,factorCoreReal,e,f,if_false,if_true]
      exact dsub_good (dgain_good A E0 D T S) (dmulZ_good K0 M)
    · simp only [factorCoreEval,factorCoreReal,e,f,if_false]
      exact dsub_good (dadd_good (dmulZ_good (dadd_good
        (dsup_good (dconst_good inside_zero) (dsub_good D (dmulZ_good A T))) (dmulZ_good K0 T)) S)
        (dmulZ_good (dsub_good A K0) E0)) (dmulZ_good K0 (dadd_good V T))
#print axioms factorCore_good

noncomputable def factorSelectedReal (c1 c2 c3 : Nat) (b ka kx ky kz kp ku kv k al1 al2 al3 be1 be2 be3 : ℝ) : ℝ :=
  let v15 := b * ka
  let v16 := (1/1 : ℝ)
  let v17 := v16 - b
  let v18 := v16 - v15
  let v19 := v16 - ka
  let v20 := b * v19
  let v21 := v15 * kx
  let v22 := v15 * ky
  let v23 := v15 * kz
  let v24 := v16 - kx
  let v25 := v15 * v24
  let v26 := min v25 v17
  let v27 := ka * kx
  let v28 := v27 * v17
  let v29 := min v26 v28
  let v30 := v29 * kp
  let v31 := v21 + v30
  let v32 := b - v22
  let v33 := (0/1 : ℝ)
  let v34 := max v33 v32
  let v35 := min v34 v18
  let v36 := ky * v18
  let v37 := min v35 v36
  let v38 := v37 * ku
  let v39 := v22 + v38
  let v40 := b - v23
  let v41 := max v33 v40
  let v42 := min v41 v20
  let v43 := kz * v20
  let v44 := min v42 v43
  let v45 := v44 * kv
  let v46 := v23 + v45
  let v47 := kp*(be1*v25+max 0 (1-be1*v17)*v27)
  let v48 := v15 - v31
  let v49 := max v33 v48
  let v50 := v39 + v46
  let v51 := (1/2 : ℝ)
  let v52 := v50 * v51
  let v53 := b - v52
  let v54 := max v33 v53
  let v55 := v39 - v46
  let v56 := |v55|
  let v66 := factorCoreReal c1 v15 v16 v49 v54 v56 v47 al1 k
  let v67 := ku*(be2*v34+max 0 (1-be2*v18)*ky)
  let v68 := b - v39
  let v69 := max v33 v68
  let v70 := v31 + v23
  let v71 := v70 * v51
  let v72 := v15 - v71
  let v73 := max v33 v72
  let v74 := v31 - v23
  let v75 := |v74|
  let v85 := factorCoreReal c2 b v16 v69 v73 v75 v67 al2 k
  let v86 := v66 + v85
  let v87 := kv*(be3*v41+max 0 (1-be3*v20)*kz)
  let v88 := v16 - v46
  let v89 := max v33 v88
  let v90 := v21 + v22
  let v91 := v90 * v51
  let v92 := v15 - v91
  let v93 := max v33 v92
  let v94 := v21 - v22
  let v95 := |v94|
  let v105 := factorCoreReal c3 v16 b v89 v93 v95 v87 al3 k
  let v106 := v86 + v105
  v106

def factorSelectedEval (c1 c2 c3 : Nat) (b ka kx ky kz kp ku kv k al1 al2 al3 be1 be2 be3 : DBand) : DBand :=
  let v15 := dmulZ b ka
  let v16 := dconst (rat 1 1)
  let v17 := dsub v16 b
  let v18 := dsub v16 v15
  let v19 := dsub v16 ka
  let v20 := dmulZ b v19
  let v21 := dmulZ v15 kx
  let v22 := dmulZ v15 ky
  let v23 := dmulZ v15 kz
  let v24 := dsub v16 kx
  let v25 := dmulZ v15 v24
  let v26 := dinf v25 v17
  let v27 := dmulZ ka kx
  let v28 := dmulZ v27 v17
  let v29 := dinf v26 v28
  let v30 := dmulZ v29 kp
  let v31 := dadd v21 v30
  let v32 := dsub b v22
  let v33 := dconst (rat 0 1)
  let v34 := dsup v33 v32
  let v35 := dinf v34 v18
  let v36 := dmulZ ky v18
  let v37 := dinf v35 v36
  let v38 := dmulZ v37 ku
  let v39 := dadd v22 v38
  let v40 := dsub b v23
  let v41 := dsup v33 v40
  let v42 := dinf v41 v20
  let v43 := dmulZ kz v20
  let v44 := dinf v42 v43
  let v45 := dmulZ v44 kv
  let v46 := dadd v23 v45
  let v47 := dcut v27 v17 v25 kp be1
  let v48 := dsub v15 v31
  let v49 := dsup v33 v48
  let v50 := dadd v39 v46
  let v51 := dconst (rat 1 2)
  let v52 := dmulZ v50 v51
  let v53 := dsub b v52
  let v54 := dsup v33 v53
  let v55 := dsub v39 v46
  let v56 := dabs v55
  let v66 := factorCoreEval c1 v15 v16 v49 v54 v56 v47 al1 k
  let v67 := dcut ky v18 v34 ku be2
  let v68 := dsub b v39
  let v69 := dsup v33 v68
  let v70 := dadd v31 v23
  let v71 := dmulZ v70 v51
  let v72 := dsub v15 v71
  let v73 := dsup v33 v72
  let v74 := dsub v31 v23
  let v75 := dabs v74
  let v85 := factorCoreEval c2 b v16 v69 v73 v75 v67 al2 k
  let v86 := dadd v66 v85
  let v87 := dcut kz v20 v41 kv be3
  let v88 := dsub v16 v46
  let v89 := dsup v33 v88
  let v90 := dadd v21 v22
  let v91 := dmulZ v90 v51
  let v92 := dsub v15 v91
  let v93 := dsup v33 v92
  let v94 := dsub v21 v22
  let v95 := dabs v94
  let v105 := factorCoreEval c3 v16 b v89 v93 v95 v87 al3 k
  let v106 := dadd v86 v105
  v106

set_option maxHeartbeats 20000000 in
theorem factorSelectedEval_good (c1 c2 c3 : Nat) {b ka kx ky kz kp ku kv k al1 al2 al3 be1 be2 be3 : DBand} {h : ℝ}
    {bL kaL kxL kyL kzL kpL kuL kvL kL al1L al2L al3L be1L be2L be3L bR kaR kxR kyR kzR kpR kuR kvR kR al1R al2R al3R be1R be2R be3R : ℝ}
    (h_b : DGood b h bL bR)
    (h_ka : DGood ka h kaL kaR)
    (h_kx : DGood kx h kxL kxR)
    (h_ky : DGood ky h kyL kyR)
    (h_kz : DGood kz h kzL kzR)
    (h_kp : DGood kp h kpL kpR)
    (h_ku : DGood ku h kuL kuR)
    (h_kv : DGood kv h kvL kvR)
    (h_k : DGood k h kL kR)
    (h_al1 : DGood al1 h al1L al1R)
    (h_al2 : DGood al2 h al2L al2R)
    (h_al3 : DGood al3 h al3L al3R)
    (h_be1 : DGood be1 h be1L be1R)
    (h_be2 : DGood be2 h be2L be2R)
    (h_be3 : DGood be3 h be3L be3R)
    : DGood (factorSelectedEval c1 c2 c3 b ka kx ky kz kp ku kv k al1 al2 al3 be1 be2 be3) h (factorSelectedReal c1 c2 c3 bL kaL kxL kyL kzL kpL kuL kvL kL al1L al2L al3L be1L be2L be3L) (factorSelectedReal c1 c2 c3 bR kaR kxR kyR kzR kpR kuR kvR kR al1R al2R al3R be1R be2R be3R) := by
  have h_v15 := dmulZ_good h_b h_ka
  have h_v16 : DGood (dconst (rat 1 1)) h (1/1:ℝ) (1/1:ℝ) := dconst_good (by simpa using contains_rat 1 1 (by decide))
  have h_v17 := dsub_good h_v16 h_b
  have h_v18 := dsub_good h_v16 h_v15
  have h_v19 := dsub_good h_v16 h_ka
  have h_v20 := dmulZ_good h_b h_v19
  have h_v21 := dmulZ_good h_v15 h_kx
  have h_v22 := dmulZ_good h_v15 h_ky
  have h_v23 := dmulZ_good h_v15 h_kz
  have h_v24 := dsub_good h_v16 h_kx
  have h_v25 := dmulZ_good h_v15 h_v24
  have h_v26 := dinf_good h_v25 h_v17
  have h_v27 := dmulZ_good h_ka h_kx
  have h_v28 := dmulZ_good h_v27 h_v17
  have h_v29 := dinf_good h_v26 h_v28
  have h_v30 := dmulZ_good h_v29 h_kp
  have h_v31 := dadd_good h_v21 h_v30
  have h_v32 := dsub_good h_b h_v22
  have h_v33 : DGood (dconst (rat 0 1)) h (0/1:ℝ) (0/1:ℝ) := dconst_good (by simpa using contains_rat 0 1 (by decide))
  have h_v34 := dsup_good h_v33 h_v32
  have h_v35 := dinf_good h_v34 h_v18
  have h_v36 := dmulZ_good h_ky h_v18
  have h_v37 := dinf_good h_v35 h_v36
  have h_v38 := dmulZ_good h_v37 h_ku
  have h_v39 := dadd_good h_v22 h_v38
  have h_v40 := dsub_good h_b h_v23
  have h_v41 := dsup_good h_v33 h_v40
  have h_v42 := dinf_good h_v41 h_v20
  have h_v43 := dmulZ_good h_kz h_v20
  have h_v44 := dinf_good h_v42 h_v43
  have h_v45 := dmulZ_good h_v44 h_kv
  have h_v46 := dadd_good h_v23 h_v45
  have h_v47 := dcut_good h_v27 h_v17 h_v25 h_kp h_be1
  have h_v48 := dsub_good h_v15 h_v31
  have h_v49 := dsup_good h_v33 h_v48
  have h_v50 := dadd_good h_v39 h_v46
  have h_v51 : DGood (dconst (rat 1 2)) h (1/2:ℝ) (1/2:ℝ) := dconst_good (by simpa using contains_rat 1 2 (by decide))
  have h_v52 := dmulZ_good h_v50 h_v51
  have h_v53 := dsub_good h_b h_v52
  have h_v54 := dsup_good h_v33 h_v53
  have h_v55 := dsub_good h_v39 h_v46
  have h_v56 := dabs_good h_v55
  have h_v66 := factorCore_good c1 h_v15 h_v16 h_v49 h_v54 h_v56 h_v47 h_al1 h_k
  have h_v67 := dcut_good h_ky h_v18 h_v34 h_ku h_be2
  have h_v68 := dsub_good h_b h_v39
  have h_v69 := dsup_good h_v33 h_v68
  have h_v70 := dadd_good h_v31 h_v23
  have h_v71 := dmulZ_good h_v70 h_v51
  have h_v72 := dsub_good h_v15 h_v71
  have h_v73 := dsup_good h_v33 h_v72
  have h_v74 := dsub_good h_v31 h_v23
  have h_v75 := dabs_good h_v74
  have h_v85 := factorCore_good c2 h_b h_v16 h_v69 h_v73 h_v75 h_v67 h_al2 h_k
  have h_v86 := dadd_good h_v66 h_v85
  have h_v87 := dcut_good h_kz h_v20 h_v41 h_kv h_be3
  have h_v88 := dsub_good h_v16 h_v46
  have h_v89 := dsup_good h_v33 h_v88
  have h_v90 := dadd_good h_v21 h_v22
  have h_v91 := dmulZ_good h_v90 h_v51
  have h_v92 := dsub_good h_v15 h_v91
  have h_v93 := dsup_good h_v33 h_v92
  have h_v94 := dsub_good h_v21 h_v22
  have h_v95 := dabs_good h_v94
  have h_v105 := factorCore_good c3 h_v16 h_b h_v89 h_v93 h_v95 h_v87 h_al3 h_k
  have h_v106 := dadd_good h_v86 h_v105
  exact h_v106

#print axioms factorSelectedEval_good
end SharpIntervals
