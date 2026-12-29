import MathProofs.CorrelationGapDiffuseSureOptimalRectangle
namespace MathProofs.DiffuseTwoSure
open Finset MathProofs.TwoSureAffineEnvelope
noncomputable section
set_option maxHeartbeats 0
variable {ι : Type*} [DecidableEq ι]

/-- Exact full maximizing set, in unnormalized lower-value/gap
coordinates. It is a closed rectangle (possibly a point or line),
with integer lower-value endpoints and half-integer gap endpoints. -/
theorem full_real_optimal_rectangle (S : Finset ι) (K : 1000  ≤  S.card) (l : ℝ)
    (lo : lambdaLower < l) (hi : l < lambdaUpper) (root : objective l=0)
    (M : 4*Real.sqrt (1/(S.card:ℝ)) < min (outsideGap l) (strongGap l*(1/100)^2)) :
    ∃p P q Q : ℕ, p ≤ P ∧ P ≤ p+1 ∧ q ≤ Q ∧ Q ≤ q+1 ∧
      ∀u v : ℝ, 0 ≤ u  →  u ≤ v  → 
      ((∀s t : ℝ, 0 ≤ s  →  s ≤ t  →  equalLoss S s t ≤ equalLoss S u v)  ↔ 
        ((p:ℝ) ≤ (S.card:ℝ)*u ∧ (S.card:ℝ)*u ≤ (P:ℝ) ∧
          (q:ℝ)/2 ≤ (S.card:ℝ)*(v-u) ∧ (S.card:ℝ)*(v-u) ≤ (Q:ℝ)/2)) := by
  classical
  let k : ℝ := S.card
  have K0 : 0<S.card := by omega
  have KP : 0<k := by dsimp [k];exact_mod_cast K0
  let F := ((range (S.card+1)) ×ˢ (range (S.card+1))).filter (fun z => gridMax S z.1 z.2)
  have allmem (p q : ℕ) : (p,q)∈F  ↔  gridMax S p q := by
    constructor
    · intro H
      exact (mem_filter.mp H).2
    · intro H
      obtain ⟨_,PH,_,QH,_,_,_,_⟩ := actual_grid_threshold S K l lo hi root M p q H
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by omega : p<S.card+1),
        mem_range.mpr (by omega : q<S.card+1)⟩,H⟩
  obtain ⟨p0,q0,H0⟩ := equal_grid_optimum S (by omega : 200 ≤ S.card) l lo hi root M
  have NE : F.Nonempty := ⟨(p0,q0),(allmem _ _).2 H0⟩
  let L := F.image Prod.fst
  let R := F.image Prod.snd
  have LN : L.Nonempty := NE.image _
  have RN : R.Nonempty := NE.image _
  let p := L.min' LN
  let P := L.max' LN
  let q := R.min' RN
  let Q := R.max' RN
  have pM : p∈L := L.min'_mem LN
  have PM : P∈L := L.max'_mem LN
  have qM : q∈R := R.min'_mem RN
  have QM : Q∈R := R.max'_mem RN
  obtain ⟨x,X,Xp⟩ := mem_image.mp pM
  obtain ⟨y,Y,YP⟩ := mem_image.mp PM
  obtain ⟨z,Z,Zq⟩ := mem_image.mp qM
  obtain ⟨w,W,WQ⟩ := mem_image.mp QM
  have Hx := (allmem x.1 x.2).1 (by simpa using X)
  have Hy := (allmem y.1 y.2).1 (by simpa using Y)
  have Hz := (allmem z.1 z.2).1 (by simpa using Z)
  have Hw := (allmem w.1 w.2).1 (by simpa using W)
  have pP : p ≤ P := L.min'_le P PM
  have qQ : q ≤ Q := R.min'_le Q QM
  have Pp : P ≤ p+1 := by
    have C := actual_grid_maximizers_close S K l lo hi root M x.1 x.2 y.1 y.2 Hx Hy
    rw [Xp,YP] at C
    exact C.2.1
  have Qq : Q ≤ q+1 := by
    have C := actual_grid_maximizers_close S K l lo hi root M z.1 z.2 w.1 w.2 Hz Hw
    rw [Zq,WQ] at C
    exact C.2.2.2
  have P00 : gridMax S p q := by
    have B := (grid_max_cross S K l lo hi root M x.1 x.2 z.1 z.2 Hx Hz).1
    rwa [Xp,Zq] at B
  have P10 : gridMax S P q := by
    have B := (grid_max_cross S K l lo hi root M y.1 y.2 z.1 z.2 Hy Hz).1
    rwa [YP,Zq] at B
  have P01 : gridMax S p Q := by
    have B := (grid_max_cross S K l lo hi root M x.1 x.2 w.1 w.2 Hx Hw).1
    rwa [Xp,WQ] at B
  have P11 : gridMax S P Q := by
    have B := (grid_max_cross S K l lo hi root M y.1 y.2 w.1 w.2 Hy Hw).1
    rwa [YP,WQ] at B
  have bounds (i j : ℕ) (J : gridMax S i j) : p ≤ i ∧ i ≤ P ∧ q ≤ j ∧ j ≤ Q := by
    have H := (allmem _ _).2 J
    have I : i∈L := mem_image.mpr ⟨(i,j),H,rfl⟩
    have J' : j∈R := mem_image.mpr ⟨(i,j),H,rfl⟩
    exact ⟨L.min'_le i I,L.le_max' i I,R.min'_le j J',R.le_max' j J'⟩
  refine ⟨p,P,q,Q,pP,Pp,qQ,Qq,?_⟩
  intro u v U0 UV
  constructor
  · intro MAX
    let U := k*u
    let T := k*(v-u)
    let i := ⌊U⌋₊
    let j := ⌊2*T⌋₊
    let a := fracPart U
    let b := fracPart (2*T)
    have AU := frac_bounds U (mul_nonneg KP.le U0)
    have BT := frac_bounds (2*T) (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) (mul_nonneg KP.le (sub_nonneg.mpr UV)))
    have I : (i:ℝ)+a=U := floor_repr U
    have J : (j:ℝ)+b=2*T := floor_repr (2*T)
    obtain ⟨H00,H10,H01,H11⟩ := real_optimizer_corners S (by omega) l lo hi root M u v U0 UV MAX
    change gridMax S i j at H00
    obtain ⟨IL,IH,JL,JH⟩ := bounds i j H00
    have L1 : (p:ℝ) ≤ (i:ℝ) := by exact_mod_cast IL
    have L2 : (q:ℝ) ≤ (j:ℝ) := by exact_mod_cast JL
    have U1 : U ≤ (P:ℝ) := by
      by_cases A : 0<a
      · have C := (bounds (i+1) j (H10 A)).2.1
        have CR : (i:ℝ)+1 ≤ (P:ℝ) := by exact_mod_cast C
        linarith only [I,AU.2,CR]
      · have CR : (i:ℝ) ≤ (P:ℝ) := by exact_mod_cast IH
        linarith only [I,le_of_not_gt A,CR]
    have U2 : T ≤ (Q:ℝ)/2 := by
      by_cases B : 0<b
      · have C := (bounds i (j+1) (H01 B)).2.2.2
        have CR : (j:ℝ)+1 ≤ (Q:ℝ) := by exact_mod_cast C
        linarith only [J,BT.2,CR]
      · have CR : (j:ℝ) ≤ (Q:ℝ) := by exact_mod_cast JH
        linarith only [J,le_of_not_gt B,CR]
    exact ⟨by linarith only [I,AU.1,L1],U1,by linarith only [J,BT.1,L2],U2⟩
  · rintro ⟨UL,UH,VL,VH⟩
    let a := k*u-(p:ℝ)
    let b := 2*k*(v-u)-(q:ℝ)
    have A0 : 0 ≤ a := by dsimp [a];linarith only [UL]
    have B0 : 0 ≤ b := by dsimp [b];nlinarith only [VL]
    have A1 : a ≤ 1 := by
      have H : (P:ℝ) ≤ (p:ℝ)+1 := by exact_mod_cast Pp
      dsimp [a];linarith only [UH,H]
    have B1 : b ≤ 1 := by
      have H : (Q:ℝ) ≤ (q:ℝ)+1 := by exact_mod_cast Qq
      dsimp [b];nlinarith only [VH,H]
    have AP : 0<a  →  p+1=P := by
      intro A
      by_contra N
      have E : P=p := by omega
      rw [E] at UH
      dsimp [a] at A
      linarith only [UH,A]
    have BQ : 0<b  →  q+1=Q := by
      intro B
      by_contra N
      have E : Q=q := by omega
      rw [E] at VH
      dsimp [b] at B
      nlinarith only [VH,B]
    have H10 : 0<a  →  gridMax S (p+1) q := by intro A;rw [AP A];exact P10
    have H01 : 0<b  →  gridMax S p (q+1) := by intro B;rw [BQ B];exact P01
    have H11 : 0<a  →  0<b  →  gridMax S (p+1) (q+1) := by intro A B;rw [AP A,BQ B];exact P11
    have E := grid_max_cell_fill S K l lo hi root M p q a b A0 A1 B0 B1 P00 H10 H01 H11
    have A : ((p:ℝ)+a)/k=u := by dsimp [a];field_simp [KP.ne'] <;> ring
    have B : ((p:ℝ)+a+((q:ℝ)+b)/2)/k=v := by dsimp [a,b];field_simp [KP.ne'] <;> ring
    change ∀s t : ℝ, 0 ≤ s  →  s ≤ t  →  equalLoss S s t  ≤  equalLoss S (((p:ℝ)+a)/k) (((p:ℝ)+a+((q:ℝ)+b)/2)/k) at E
    rwa [A,B] at E

/-- Exactly 1, 2 or 4 maximizing grid pairs are possible. -/
theorem grid_max_count_dichotomy (S : Finset ι) (K : 1000  ≤  S.card) (l : ℝ)
    (lo : lambdaLower < l) (hi : l < lambdaUpper) (root : objective l=0)
    (M : 4*Real.sqrt (1/(S.card:ℝ)) < min (outsideGap l) (strongGap l*(1/100)^2)) :
    ∃F : Finset (ℕ×ℕ), (∀p q : ℕ, (p,q)∈F  ↔  gridMax S p q) ∧
      (F.card=1 ∨ F.card=2 ∨ F.card=4) := by
  obtain ⟨p,P,q,Q,A,B,C,D,H⟩ := full_real_optimal_rectangle S K l lo hi root M
  let k : ℝ := S.card
  have KP : 0<k := by dsimp [k];exact_mod_cast (show 0<S.card by omega)
  let L := Finset.Icc p P
  let R := Finset.Icc q Q
  let F := L ×ˢ R
  refine ⟨F,?_,?_⟩
  · intro i j
    let u := (i:ℝ)/k
    let v := ((i:ℝ)+(j:ℝ)/2)/k
    have U0 : 0 ≤ u := by dsimp [u];positivity
    have UV : u ≤ v := by dsimp [u,v];apply div_le_div_of_nonneg_right _ KP.le;linarith only [show 0 ≤ (j:ℝ)/2 by positivity]
    have UI : k*u=(i:ℝ) := by dsimp [u];field_simp [KP.ne']
    have VJ : k*(v-u)=(j:ℝ)/2 := by dsimp [u,v];field_simp [KP.ne'] <;> ring
    have E := H u v U0 UV
    change gridMax S i j  ↔  (p:ℝ) ≤ k*u ∧ k*u ≤ (P:ℝ) ∧ (q:ℝ)/2 ≤ k*(v-u) ∧ k*(v-u) ≤ (Q:ℝ)/2 at E
    rw [UI,VJ] at E
    change (i,j)∈L ×ˢ R  ↔  gridMax S i j
    rw [E,mem_product]
    simp only [L,R,mem_Icc]
    constructor
    · rintro ⟨⟨A,B⟩,⟨C,D⟩⟩
      exact ⟨by exact_mod_cast A,by exact_mod_cast B,
        div_le_div_of_nonneg_right (by exact_mod_cast C) (by norm_num),
        div_le_div_of_nonneg_right (by exact_mod_cast D) (by norm_num)⟩
    · rintro ⟨A,B,C,D⟩
      have C' : (q:ℝ) ≤ (j:ℝ) := by linarith only [C]
      have D' : (j:ℝ) ≤ (Q:ℝ) := by linarith only [D]
      exact ⟨⟨by exact_mod_cast A,by exact_mod_cast B⟩,⟨by exact_mod_cast C',by exact_mod_cast D'⟩⟩
  · change (L ×ˢ R).card=1 ∨ (L ×ˢ R).card=2 ∨ (L ×ˢ R).card=4
    simp only [card_product,L,R,Nat.card_Icc]
    have AP : P+1-p=1 ∨ P+1-p=2 := by omega
    have BQ : Q+1-q=1 ∨ Q+1-q=2 := by omega
    rcases AP with X|X <;> rcases BQ with Y|Y <;> simp [X,Y]

#print axioms grid_max_count_dichotomy

#print axioms full_real_optimal_rectangle
end
end MathProofs.DiffuseTwoSure
