import MathProofs.CorrelationGapBlockMinimumThreeGlobalFace
namespace MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global
open MathProofs.CorrelationGapBlock
open Finset hiding expect
open Matrix
noncomputable section
set_option maxHeartbeats 600000

def faceActive (K:Fin 151 → ℚ)(A:Fin 151 → Fin 4 → ℚ)(x y:ℚ)(i:Fin 151):Prop:=
  K i*x+(∑j,A i j*(![1,3,5,3]:Fin 4 → ℚ) j)=endData i+y
instance faceActiveDecidable (K:Fin 151 → ℚ)(A:Fin 151 → Fin 4 → ℚ)(x y:ℚ)(i:Fin 151):
    Decidable (faceActive K A x y i):=by unfold faceActive;infer_instance

def faceTight (K:Fin 151 → ℚ)(A:Fin 151 → Fin 4 → ℚ)(i:Fin 151)(x:Triple):Prop:=
  rewardQ roots (maskData i) x=K i*(x.1:ℚ)*x.2.1*x.2.2+∑j,A i j*featureQ x j
instance faceTightDecidable (K:Fin 151 → ℚ)(A:Fin 151 → Fin 4 → ℚ)(i:Fin 151)(x:Triple):
    Decidable (faceTight K A i x):=by unfold faceTight;infer_instance

theorem moment_cast (A:Fin 4 → ℚ):
    (∑j,(A j:ℝ)*momentVector 3 j)=((∑j,A j*(![1,3,5,3]:Fin 4 → ℚ) j:ℚ):ℝ):=by
  push_cast
  apply sum_congr rfl
  intro j _
  fin_cases j <;> norm_num [momentVector]

/-- At every strict interior product value of an affine segment, both endpoint
constraints must be tight, and the law must be supported by that mask's exact
rational contact set. Conversely these conditions suffice for sharpness. -/
theorem interior_face_table (K:Fin 151 → ℚ)(A:Fin 151 → Fin 4 → ℚ)(x0 x1 y0 y1:ℚ)
    (hx:x0 < x1)
    (certs:∀i,rationalCert 3 roots (maskData i) (K i) (A i))
    (end0:∀i,K i*x0+∑j,A i j*(![1,3,5,3]:Fin 4 → ℚ) j ≤ endData i+y0)
    (end1:∀i,K i*x1+∑j,A i j*(![1,3,5,3]:Fin 4 → ℚ) j ≤ endData i+y1)
    (p:SortedGrid 3 → ℝ)(pn:∀x,0 ≤ p x)(mom:GridMoments p)
    (g:ℝ)(G:(∑x,p x*gridProd x)=g)(lo:(x0:ℝ) < g)(hi:g < (x1:ℝ)):
    let C:ℝ:=(y0:ℝ)+((y1:ℝ)-(y0:ℝ))*((g-(x0:ℝ))/((x1:ℝ)-(x0:ℝ)))
    (∀t:ℝ,0 ≤ t → t ≤ 1/6 → C/2 ≤ tvDistance p (massN pt (weight t))) ↔ ∃i:Fin 151,faceActive K A x0 y0 i∧faceActive K A x1 y1 i∧
        ∀x,0 < p x → faceTight K A i (toTriple x):=by
  dsimp only
  let C:ℝ:=(y0:ℝ)+((y1:ℝ)-(y0:ℝ))*((g-(x0:ℝ))/((x1:ℝ)-(x0:ℝ)))
  have h:(x0:ℝ) < (x1:ℝ):=by exact_mod_cast hx
  have P (i:Fin 151)(x:SortedGrid 3):rewardR pt (fun j=> (maskData i j:ℝ)) x ≤ (K i:ℝ)*gridProd x+∑j,(A i j:ℝ)*gridFeature x j:=
    rationalCert_bound pt FiniteMinimum3.point_inj roots (by intro j;simp [pt,FiniteMinimum3.point,roots,toTriple_tripleToGrid]) _ _ _ (certs i) x
  have D0 (i:Fin 151):(K i:ℝ)*(x0:ℝ)+∑j,(A i j:ℝ)*momentVector 3 j ≤ (endData i:ℝ)+(y0:ℝ):=by
    rw [moment_cast]
    exact_mod_cast end0 i
  have D1 (i:Fin 151):(K i:ℝ)*(x1:ℝ)+∑j,(A i j:ℝ)*momentVector 3 j ≤ (endData i:ℝ)+(y1:ℝ):=by
    rw [moment_cast]
    exact_mod_cast end1 i
  have B (i:Fin 151):(K i:ℝ)*(∑x,p x*gridProd x)+∑j,(A i j:ℝ)*momentVector 3 j ≤ C+(endData i:ℝ):=by
    rw [G]
    have T:=affine_interval_le (K i:ℝ) (∑j,(A i j:ℝ)*momentVector 3 j)
      (x0:ℝ) (x1:ℝ) ((endData i:ℝ)+(y0:ℝ)) ((endData i:ℝ)+(y1:ℝ)) g h (D0 i) (D1 i) lo.le hi.le
    dsimp [C]
    linarith only [T]
  change (∀t:ℝ,0 ≤ t → t ≤ 1/6 → C/2 ≤ tvDistance p (massN pt (weight t))) ↔ _
  rw [face_iff p pn mom (fun i=> (K i:ℝ)) (fun i j=> (A i j:ℝ)) C P B]
  constructor
  · rintro ⟨i,T,S⟩
    rw [G] at T
    have I:C+(endData i:ℝ)=
        (((x1:ℝ)-g)*((endData i:ℝ)+(y0:ℝ))+(g-(x0:ℝ))*((endData i:ℝ)+(y1:ℝ)))/((x1:ℝ)-(x0:ℝ)):=by
      dsimp [C]
      field_simp [sub_ne_zero.mpr h.ne'] <;> ring
    rw [I] at T
    obtain ⟨T0,T1⟩:=affine_line_tight (K i:ℝ) (∑j,(A i j:ℝ)*momentVector 3 j)
      (x0:ℝ) (x1:ℝ) ((endData i:ℝ)+(y0:ℝ)) ((endData i:ℝ)+(y1:ℝ)) g h lo hi (D0 i) (D1 i) T
    refine ⟨i,?_,?_,?_⟩
    · unfold faceActive
      rw [moment_cast] at T0
      exact_mod_cast T0
    · unfold faceActive
      rw [moment_cast] at T1
      exact_mod_cast T1
    · intro x hp
      exact (rational_face_point_eq _ _ _ x).mp (S x hp)
  · rintro ⟨i,T0,T1,S⟩
    have E0:(K i:ℝ)*(x0:ℝ)+∑j,(A i j:ℝ)*momentVector 3 j=(endData i:ℝ)+(y0:ℝ):=by
      rw [moment_cast]
      unfold faceActive at T0
      exact_mod_cast T0
    have E1:(K i:ℝ)*(x1:ℝ)+∑j,(A i j:ℝ)*momentVector 3 j=(endData i:ℝ)+(y1:ℝ):=by
      rw [moment_cast]
      unfold faceActive at T1
      exact_mod_cast T1
    refine ⟨i,?_,?_⟩
    · rw [G]
      dsimp [C]
      have N:((x1:ℝ)-(x0:ℝ)) ≠ 0:=sub_ne_zero.mpr h.ne'
      have T:=congrArg (fun z:ℝ=> z*((x1:ℝ)-g)) E0
      have U:=congrArg (fun z:ℝ=> z*(g-(x0:ℝ))) E1
      field_simp [N]
      nlinarith only [T,U]
    · intro x hp
      exact (rational_face_point_eq _ _ _ x).mpr (S x hp)
/-- The same criterion at a single endpoint uses only the constraint at
that endpoint; it includes additional equality faces at crossings. -/
theorem endpoint_face_table (K:Fin 151→ℚ)(A:Fin 151→Fin 4→ℚ)(x0 y0:ℚ)
    (certs:∀i,rationalCert 3 roots (maskData i) (K i) (A i))
    (end0:∀i,K i*x0+∑j,A i j*(![1,3,5,3]:Fin 4→ℚ) j≤endData i+y0)
    (p:SortedGrid 3→ℝ)(pn:∀x,0≤p x)(mom:GridMoments p)
    (G:(∑x,p x*gridProd x)=(x0:ℝ)):
    (∀t:ℝ,0≤t → t≤1/6 → (y0:ℝ)/2≤tvDistance p (massN pt (weight t))) ↔
      ∃i:Fin 151,faceActive K A x0 y0 i∧faceActive K A x0 y0 i∧
        ∀x,0<p x → faceTight K A i (toTriple x):=by
  have P (i:Fin 151)(x:SortedGrid 3):rewardR pt (fun j=>(maskData i j:ℝ)) x≤
      (K i:ℝ)*gridProd x+∑j,(A i j:ℝ)*gridFeature x j:=
    rationalCert_bound pt FiniteMinimum3.point_inj roots (by intro j;simp [pt,FiniteMinimum3.point,roots,toTriple_tripleToGrid]) _ _ _ (certs i) x
  have B (i:Fin 151):(K i:ℝ)*(∑x,p x*gridProd x)+∑j,(A i j:ℝ)*momentVector 3 j≤(y0:ℝ)+(endData i:ℝ):=by
    rw [G,moment_cast,add_comm (y0:ℝ)]
    exact_mod_cast end0 i
  rw [face_iff p pn mom (fun i=>(K i:ℝ)) (fun i j=>(A i j:ℝ)) (y0:ℝ) P B]
  constructor
  · rintro ⟨i,T,S⟩
    rw [G,moment_cast,add_comm (y0:ℝ)] at T
    have H:faceActive K A x0 y0 i:=by unfold faceActive;exact_mod_cast T
    exact ⟨i,H,H,fun x hp=>(rational_face_point_eq _ _ _ x).mp (S x hp)⟩
  · rintro ⟨i,H,_,S⟩
    refine ⟨i,?_,fun x hp=>(rational_face_point_eq _ _ _ x).mpr (S x hp)⟩
    rw [G,moment_cast,add_comm (y0:ℝ)]
    unfold faceActive at H
    exact_mod_cast H

#print axioms endpoint_face_table
#print axioms interior_face_table
end
end MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global
