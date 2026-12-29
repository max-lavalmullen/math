import MathProofs.CorrelationGapDiffuseSureEqualGridThresholdActual
namespace MathProofs.DiffuseTwoSure
open Finset MathProofs.TwoSureAffineEnvelope
noncomputable section
set_option maxHeartbeats 0
variable {ι : Type*} [DecidableEq ι]

theorem fraction_lt_one (t : ℝ) (T : 0 ≤ t) : fracPart t < 1 := by
  unfold fracPart
  have H := Nat.lt_floor_add_one t
  linarith

/-- Every positive-weight corner of a zero convex combination of
nonpositive values is zero. In particular a strictly fractional
coordinate forces at least two maximizing grid vertices. -/
theorem zero_grid_corner_weights (a b z00 z10 z01 z11 : ℝ)
    (A0 : 0 ≤ a) (A1 : a < 1) (B0 : 0 ≤ b) (B1 : b < 1)
    (Z00 : z00 ≤ 0) (Z10 : z10 ≤ 0) (Z01 : z01 ≤ 0) (Z11 : z11 ≤ 0)
    (E : (1-a)*(1-b)*z00+a*(1-b)*z10+(1-a)*b*z01+a*b*z11=0) :
    z00=0 ∧ (0<a → z10=0) ∧ (0<b → z01=0) ∧ (0<a → 0<b → z11=0) := by
  have W00 : 0 < (1-a)*(1-b) := mul_pos (sub_pos.mpr A1) (sub_pos.mpr B1)
  have W10 : 0 ≤ a*(1-b) := mul_nonneg A0 (sub_nonneg.mpr B1.le)
  have W01 : 0 ≤ (1-a)*b := mul_nonneg (sub_nonneg.mpr A1.le) B0
  have W11 : 0 ≤ a*b := mul_nonneg A0 B0
  have N00 := mul_nonpos_of_nonneg_of_nonpos W00.le Z00
  have N10 := mul_nonpos_of_nonneg_of_nonpos W10 Z10
  have N01 := mul_nonpos_of_nonneg_of_nonpos W01 Z01
  have N11 := mul_nonpos_of_nonneg_of_nonpos W11 Z11
  refine ⟨?_,?_,?_,?_⟩
  · have P : ((1-a)*(1-b))*z00=0 := by linarith only [E,N00,N10,N01,N11]
    exact (mul_eq_zero.mp P).resolve_left W00.ne'
  · intro A
    have P : (a*(1-b))*z10=0 := by linarith only [E,N00,N10,N01,N11]
    exact (mul_eq_zero.mp P).resolve_left (mul_pos A (sub_pos.mpr B1)).ne'
  · intro B
    have P : ((1-a)*b)*z01=0 := by linarith only [E,N00,N10,N01,N11]
    exact (mul_eq_zero.mp P).resolve_left (mul_pos (sub_pos.mpr A1) B).ne'
  · intro A B
    have P : (a*b)*z11=0 := by linarith only [E,N00,N10,N01,N11]
    exact (mul_eq_zero.mp P).resolve_left (mul_pos A B).ne'

def gridMax (S : Finset ι) (p q : ℕ) : Prop :=
  ∀s t : ℝ, 0 ≤ s → s ≤ t →
    equalLoss S s t ≤ equalLoss S ((p:ℝ)/(S.card:ℝ)) (((p:ℝ)+(q:ℝ)/2)/(S.card:ℝ))

/-- All real maximizing pairs lie in a grid cell whose positive-weight
vertices are themselves genuine global maximizers, not just extrema of
the signed relaxation. -/
theorem real_optimizer_corners (S : Finset ι) (K : 200 ≤ S.card) (l : ℝ)
    (lo : lambdaLower < l) (hi : l < lambdaUpper) (root : objective l=0)
    (M : 4*Real.sqrt (1/(S.card:ℝ)) < min (outsideGap l) (strongGap l*(1/100)^2))
    (u v : ℝ) (U0 : 0 ≤ u) (UV : u ≤ v)
    (MAX : ∀s t : ℝ, 0 ≤ s → s ≤ t → equalLoss S s t ≤ equalLoss S u v) :
    let U := (S.card:ℝ)*u
    let T := (S.card:ℝ)*(v-u)
    let p := ⌊U⌋₊
    let q := ⌊2*T⌋₊
    let a := fracPart U
    let b := fracPart (2*T)
    gridMax S p q ∧ (0<a → gridMax S (p+1) q) ∧
      (0<b → gridMax S p (q+1)) ∧ (0<a → 0<b → gridMax S (p+1) (q+1)) := by
  have K0 : 0 < S.card := by omega
  let k : ℝ := S.card
  have KP : 0 < k := by dsimp [k];exact_mod_cast K0
  have K200 : 200 ≤ k := by dsimp [k];exact_mod_cast K
  obtain ⟨_,_,XP,X1,B0,_,_,_,_,_⟩ := critical_properties l lo.le hi.le
  have W : 0 ≤ 1-Xcrit l := by linarith
  have WZ : 1-Xcrit l ≤ 1-Xcrit l+Bcrit l := by linarith
  have HM := MAX _ _ W WZ
  obtain ⟨U1,V,D,near⟩ := equal_loss_localize S K0 l u v (1/100) lo hi root U0 UV (by norm_num) M HM
  let U := k*u
  let T := k*(v-u)
  let r := equalLoss S u v
  have U0' : 0 ≤ U := mul_nonneg KP.le U0
  have T0 : 0 ≤ T := mul_nonneg KP.le (sub_nonneg.mpr UV)
  have UI : U/k=u := by dsimp [U];field_simp [ne_of_gt KP]
  have VI : (U+T)/k=v := by dsimp [U,T];field_simp [ne_of_gt KP] <;> ring
  have F := grid_corner_feasible l k u v U T lo hi K200 near (by dsimp [U];simp) (by dsimp [T];simp)
  have G : gridObjective S.card r U T=0 := by
    rw [grid_objective_identity S K0 U T r F.1 F.2.1 F.2.2.1 F.2.2.2,UI,VI]
    change gridLossDen S.card U T*(r-r)=0
    ring
  let p : ℕ := ⌊U⌋₊
  let q : ℕ := ⌊2*T⌋₊
  let a := fracPart U
  let b := fracPart (2*T)
  have A := frac_bounds U U0'
  have B := frac_bounds (2*T) (by positivity)
  have A1 : a < 1 := fraction_lt_one U U0'
  have B1 : b < 1 := fraction_lt_one (2*T) (by positivity)
  have PA : (p:ℝ)+a=U := floor_repr U
  have QB : ((q:ℝ)+b)/2=T := by
    have E := floor_repr (2*T)
    change (q:ℝ)+b=2*T at E
    linarith
  have PU : |(p:ℝ)-U| ≤ 1 := by rw [abs_le];constructor <;> linarith only [PA,A.1,A.2]
  have PU' : |(p:ℝ)+1-U| ≤ 1 := by rw [abs_le];constructor <;> linarith only [PA,A.1,A.2]
  have QT : |(q:ℝ)/2-T| ≤ 1/2 := by rw [abs_le];constructor <;> linarith only [QB,B.1,B.2]
  have QT' : |((q:ℝ)+1)/2-T| ≤ 1/2 := by rw [abs_le];constructor <;> linarith only [QB,B.1,B.2]
  have nonpos (P Q : ℝ) (HP : |P-U| ≤ 1) (HQ : |Q-T| ≤ 1/2) :
      gridObjective S.card r P Q ≤ 0 := by
    obtain ⟨P0,Q0,H1,H2⟩ := grid_corner_feasible l k u v P Q lo hi K200 near HP HQ
    rw [grid_objective_identity S K0 P Q r P0 Q0 H1 H2]
    apply mul_nonpos_of_nonneg_of_nonpos (grid_loss_den_pos S.card K0 P Q H1).le
    exact sub_nonpos.mpr (MAX _ _ (div_nonneg P0 KP.le) (div_le_div_of_nonneg_right (by linarith) KP.le))
  have E := grid_rectangle_interp S.card p q r a b A.1 A.2 B.1 B.2
  rw [PA,QB,G] at E
  obtain ⟨H00,H10,H01,H11⟩ := zero_grid_corner_weights a b _ _ _ _ A.1 A1 B.1 B1
    (nonpos _ _ PU QT) (nonpos _ _ PU' QT) (nonpos _ _ PU QT') (nonpos _ _ PU' QT') E.symm
  have finish (p' q' : ℕ) (HP : |(p':ℝ)-U| ≤ 1) (HQ : |(q':ℝ)/2-T| ≤ 1/2)
      (Z : gridObjective S.card r p' ((q':ℝ)/2)=0) : gridMax S p' q' := by
    obtain ⟨P0,Q0,H1,H2⟩ := grid_corner_feasible l k u v p' ((q':ℝ)/2) lo hi K200 near HP HQ
    have V := (grid_actual_objective S K0 p' ((q':ℝ)/2) r P0 Q0 H1 H2).1 (by rw [Z])
    intro x y X XY
    exact (MAX x y X XY).trans V
  change gridMax S p q ∧ (0<a → gridMax S (p+1) q) ∧
      (0<b → gridMax S p (q+1)) ∧ (0<a → 0<b → gridMax S (p+1) (q+1))
  exact ⟨finish p q PU QT H00, fun X=>finish (p+1) q (by simpa using PU') QT (by simpa using H10 X),
    fun X=>finish p (q+1) PU (by simpa using QT') (by simpa using H01 X),
    fun X Y=>finish (p+1) (q+1) (by simpa using PU') (by simpa using QT') (by simpa using H11 X Y)⟩

theorem real_optimizer_grid_unique (S : Finset ι) (K : 200 ≤ S.card) (l : ℝ)
    (lo : lambdaLower < l) (hi : l < lambdaUpper) (root : objective l=0)
    (M : 4*Real.sqrt (1/(S.card:ℝ)) < min (outsideGap l) (strongGap l*(1/100)^2))
    (ONE : ∀p q a b : ℕ, gridMax S p q → gridMax S a b → (p,q)=(a,b))
    (u v : ℝ) (U0 : 0 ≤ u) (UV : u ≤ v)
    (MAX : ∀s t : ℝ, 0 ≤ s → s ≤ t → equalLoss S s t ≤ equalLoss S u v) :
    ∃p q : ℕ, gridMax S p q ∧ u=(p:ℝ)/(S.card:ℝ) ∧
      v=((p:ℝ)+(q:ℝ)/2)/(S.card:ℝ) := by
  let k : ℝ := S.card
  have KP : 0 < k := by dsimp [k];exact_mod_cast (show 0 < S.card by omega)
  let U := k*u
  let T := k*(v-u)
  let p := ⌊U⌋₊
  let q := ⌊2*T⌋₊
  let a := fracPart U
  let b := fracPart (2*T)
  have A := frac_bounds U (mul_nonneg KP.le U0)
  have B := frac_bounds (2*T) (mul_nonneg (show (0:ℝ)≤2 by norm_num) (mul_nonneg KP.le (sub_nonneg.mpr UV)))
  obtain ⟨H00,H10,H01,H11⟩ := real_optimizer_corners S K l lo hi root M u v U0 UV MAX
  change gridMax S p q at H00
  have A0 : a=0 := by
    by_contra N
    have X : 0<a := lt_of_le_of_ne A.1 (Ne.symm N)
    have H := ONE p q (p+1) q H00 (H10 X)
    have F := congrArg Prod.fst H
    omega
  have B0 : b=0 := by
    by_contra N
    have X : 0<b := lt_of_le_of_ne B.1 (Ne.symm N)
    have H := ONE p q p (q+1) H00 (H01 X)
    have F := congrArg Prod.snd H
    omega
  have PA : (p:ℝ)+a=U := floor_repr U
  have QB : (q:ℝ)+b=2*T := floor_repr (2*T)
  rw [A0,add_zero] at PA
  rw [B0,add_zero] at QB
  refine ⟨p,q,H00,?_,?_⟩
  · change u=(p:ℝ)/k
    apply (eq_div_iff KP.ne').2
    unfold U at PA
    linarith only [PA,mul_comm u k]
  · change v=((p:ℝ)+(q:ℝ)/2)/k
    apply (eq_div_iff KP.ne').2
    unfold U at PA
    unfold T at QB
    nlinarith only [PA,QB,mul_comm v k,mul_comm u k]

#print axioms zero_grid_corner_weights
#print axioms real_optimizer_corners
#print axioms real_optimizer_grid_unique
end
end MathProofs.DiffuseTwoSure
