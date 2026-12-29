import MathProofs.CorrelationGapDiffuseSureContinuousOptimum
import MathProofs.CorrelationGapDiffuseSureGridOptimalClose
namespace MathProofs.DiffuseTwoSure
open Finset MathProofs.TwoSureAffineEnvelope
noncomputable section
set_option maxHeartbeats 0
variable {ι : Type*} [DecidableEq ι]

/-- The global maximizing lattice set is a Cartesian product, rather
than an arbitrary subset of the four possible adjacent vertices. -/
theorem grid_max_cross (S : Finset ι) (K : 1000 ≤ S.card) (l : ℝ)
    (lo : lambdaLower < l) (hi : l < lambdaUpper) (root : objective l=0)
    (M : 4*Real.sqrt (1/(S.card:ℝ)) < min (outsideGap l) (strongGap l*(1/100)^2))
    (p q a b : ℕ) (P : gridMax S p q) (Q : gridMax S a b) :
    gridMax S p b ∧ gridMax S a q := by
  have K0 : 0 < S.card := by omega
  let k : ℝ := S.card
  have KP : 0 < k := by dsimp [k];exact_mod_cast K0
  have K200 : 200 ≤ k := by dsimp [k];exact_mod_cast (show 200 ≤ S.card by omega)
  let u := (p:ℝ)/k
  let v := ((p:ℝ)+(q:ℝ)/2)/k
  let r := equalLoss S u v
  have U0 : 0 ≤ u := by dsimp [u];positivity
  have UV : u ≤ v := by dsimp [u,v];apply div_le_div_of_nonneg_right _ KP.le;linarith only [show 0≤(q:ℝ)/2 by positivity]
  have A0 : 0 ≤ (a:ℝ)/k := by positivity
  have AB : (a:ℝ)/k ≤ ((a:ℝ)+(b:ℝ)/2)/k := by apply div_le_div_of_nonneg_right _ KP.le;linarith only [show 0≤(b:ℝ)/2 by positivity]
  have EQ : equalLoss S ((a:ℝ)/k) (((a:ℝ)+(b:ℝ)/2)/k)=r :=
    le_antisymm (P _ _ A0 AB) (Q _ _ U0 UV)
  obtain ⟨_,_,XP,X1,B0,_,_,_,_,_⟩ := critical_properties l lo.le hi.le
  have W : 0 ≤ 1-Xcrit l := by linarith
  have WZ : 1-Xcrit l ≤ 1-Xcrit l+Bcrit l := by linarith
  have HM := P _ _ W WZ
  obtain ⟨U1,V,D,near⟩ := equal_loss_localize S K0 l u v (1/100) lo hi root U0 UV (by norm_num) M HM
  obtain ⟨PA,AP,QB,BQ⟩ := actual_grid_maximizers_close S K l lo hi root M p q a b P Q
  have UC : k*u=(p:ℝ) := by dsimp [u];field_simp [KP.ne']
  have DC : k*(v-u)=(q:ℝ)/2 := by dsimp [v,u];field_simp [KP.ne'] <;> ring
  have PU : |(p:ℝ)-k*u| ≤ 1 := by rw [UC];simp
  have AU : |(a:ℝ)-k*u| ≤ 1 := by
    rw [UC,abs_le]
    have X : (p:ℝ)≤(a:ℝ)+1 := by exact_mod_cast PA
    have Y : (a:ℝ)≤(p:ℝ)+1 := by exact_mod_cast AP
    constructor <;> linarith only [X,Y]
  have QD : |(q:ℝ)/2-k*(v-u)| ≤ 1/2 := by rw [DC];simp
  have BD : |(b:ℝ)/2-k*(v-u)| ≤ 1/2 := by
    rw [DC,abs_le]
    have X : (q:ℝ)≤(b:ℝ)+1 := by exact_mod_cast QB
    have Y : (b:ℝ)≤(q:ℝ)+1 := by exact_mod_cast BQ
    constructor <;> linarith only [X,Y]
  have F00 := grid_corner_feasible l k u v p ((q:ℝ)/2) lo hi K200 near PU QD
  have F11 := grid_corner_feasible l k u v a ((b:ℝ)/2) lo hi K200 near AU BD
  have F01 := grid_corner_feasible l k u v p ((b:ℝ)/2) lo hi K200 near PU BD
  have F10 := grid_corner_feasible l k u v a ((q:ℝ)/2) lo hi K200 near AU QD
  have Z00 : gridObjective S.card r p ((q:ℝ)/2)=0 := by
    rw [grid_objective_identity S K0 p ((q:ℝ)/2) r F00.1 F00.2.1 F00.2.2.1 F00.2.2.2]
    change gridLossDen S.card p ((q:ℝ)/2)*(r-r)=0
    ring
  have Z11 : gridObjective S.card r a ((b:ℝ)/2)=0 := by
    rw [grid_objective_identity S K0 a ((b:ℝ)/2) r F11.1 F11.2.1 F11.2.2.1 F11.2.2.2]
    rw [show equalLoss S ((a:ℝ)/(S.card:ℝ)) (((a:ℝ)+(b:ℝ)/2)/(S.card:ℝ))=r from EQ,sub_self,mul_zero]
  have N (U D : ℝ) (F : 0 ≤ U ∧ 0 ≤ D ∧ k ≤ U+D ∧ D ≤ U/2) :
      gridObjective S.card r U D ≤ 0 := by
    rw [grid_objective_identity S K0 U D r F.1 F.2.1 F.2.2.1 F.2.2.2]
    exact mul_nonpos_of_nonneg_of_nonpos (grid_loss_den_pos S.card K0 U D F.2.2.1).le
      (sub_nonpos.mpr (P _ _ (div_nonneg F.1 KP.le) (div_le_div_of_nonneg_right (by linarith only [F.2.1]) KP.le)))
  have E : gridObjective S.card r p ((b:ℝ)/2)+gridObjective S.card r a ((q:ℝ)/2)=
      gridObjective S.card r p ((q:ℝ)/2)+gridObjective S.card r a ((b:ℝ)/2) := by
    unfold gridObjective
    ring
  have Z01 : gridObjective S.card r p ((b:ℝ)/2)=0 := by
    linarith only [E,Z00,Z11,N _ _ F01,N _ _ F10]
  have Z10 : gridObjective S.card r a ((q:ℝ)/2)=0 := by
    linarith only [E,Z00,Z11,N _ _ F01,N _ _ F10]
  have finish (p' q' : ℕ) (F : 0 ≤ (p':ℝ) ∧ 0 ≤ (q':ℝ)/2 ∧ k ≤ (p':ℝ)+(q':ℝ)/2 ∧ (q':ℝ)/2 ≤ (p':ℝ)/2)
      (Z : gridObjective S.card r p' ((q':ℝ)/2)=0) : gridMax S p' q' := by
    have H := (grid_actual_objective S K0 p' ((q':ℝ)/2) r F.1 F.2.1 F.2.2.1 F.2.2.2).1 (by rw [Z])
    intro s t S0 ST
    exact (P s t S0 ST).trans H
  exact ⟨finish p b F01 Z01,finish a q F10 Z10⟩

/-- Interpolating maximizing vertices inside a single grid cell gives
a continuous maximizer whenever the active vertices are maximizing. -/
theorem grid_max_cell_fill (S : Finset ι) (K : 1000 ≤ S.card) (l : ℝ)
    (lo : lambdaLower < l) (hi : l < lambdaUpper) (root : objective l=0)
    (M : 4*Real.sqrt (1/(S.card:ℝ)) < min (outsideGap l) (strongGap l*(1/100)^2))
    (p q : ℕ) (a b : ℝ) (A0 : 0 ≤ a) (A1 : a ≤ 1) (B0 : 0 ≤ b) (B1 : b ≤ 1)
    (P : gridMax S p q) (P10 : 0<a → gridMax S (p+1) q)
    (P01 : 0<b → gridMax S p (q+1)) (P11 : 0<a → 0<b → gridMax S (p+1) (q+1)) :
    ∀s t : ℝ, 0 ≤ s → s ≤ t →
      equalLoss S s t ≤ equalLoss S (((p:ℝ)+a)/(S.card:ℝ))
        (((p:ℝ)+a+((q:ℝ)+b)/2)/(S.card:ℝ)) := by
  have K0 : 0 < S.card := by omega
  let k : ℝ := S.card
  have KP : 0 < k := by dsimp [k];exact_mod_cast K0
  have K200 : 200 ≤ k := by dsimp [k];exact_mod_cast (show 200 ≤ S.card by omega)
  let u := (p:ℝ)/k
  let v := ((p:ℝ)+(q:ℝ)/2)/k
  let r := equalLoss S u v
  have U0 : 0 ≤ u := by dsimp [u];positivity
  have UV : u ≤ v := by dsimp [u,v];apply div_le_div_of_nonneg_right _ KP.le;linarith only [show 0≤(q:ℝ)/2 by positivity]
  obtain ⟨_,_,XP,X1,B0',_,_,_,_,_⟩ := critical_properties l lo.le hi.le
  have W : 0 ≤ 1-Xcrit l := by linarith
  have WZ : 1-Xcrit l ≤ 1-Xcrit l+Bcrit l := by linarith
  have HM := P _ _ W WZ
  obtain ⟨U1,V,D,near⟩ := equal_loss_localize S K0 l u v (1/100) lo hi root U0 UV (by norm_num) M HM
  have UC : k*u=(p:ℝ) := by dsimp [u];field_simp [KP.ne']
  have DC : k*(v-u)=(q:ℝ)/2 := by dsimp [v,u];field_simp [KP.ne'] <;> ring
  have F (x y : ℝ) (X0 : 0 ≤ x) (X1 : x ≤ 1) (Y0 : 0 ≤ y) (Y1 : y ≤ 1) :=
    grid_corner_feasible l k u v ((p:ℝ)+x) (((q:ℝ)+y)/2) lo hi K200 near
      (by rw [UC,abs_le];constructor <;> linarith) (by rw [DC,abs_le];constructor <;> linarith)
  have Z (i j : ℕ) (I : i≤1) (J : j≤1) (Q : gridMax S (p+i) (q+j)) :
      gridObjective S.card r ((p:ℝ)+(i:ℝ)) (((q:ℝ)+(j:ℝ))/2)=0 := by
    have FI := F i j (by positivity) (by exact_mod_cast I) (by positivity) (by exact_mod_cast J)
    rw [grid_objective_identity S K0 _ _ r FI.1 FI.2.1 FI.2.2.1 FI.2.2.2]
    have E : equalLoss S (((p:ℝ)+(i:ℝ))/k) ((((p:ℝ)+(i:ℝ))+((q:ℝ)+(j:ℝ))/2)/k)=r := by
      apply le_antisymm
      · exact P _ _ (div_nonneg FI.1 KP.le) (div_le_div_of_nonneg_right (by linarith only [FI.2.1]) KP.le)
      · simpa only [Nat.cast_add] using Q _ _ U0 UV
    change gridLossDen S.card _ _*(equalLoss S _ _-r)=0
    rw [E,sub_self,mul_zero]
  have Z00 : gridObjective S.card r p ((q:ℝ)/2)=0 := by simpa using Z 0 0 (by decide) (by decide) (by simpa using P)
  have Z10 : a*(1-b)*gridObjective S.card r ((p:ℝ)+1) ((q:ℝ)/2)=0 := by
    by_cases H : 0<a
    · have E := Z 1 0 (by decide) (by decide) (by simpa using P10 H)
      simpa using congrArg (fun x => a*(1-b)*x) E
    · have E : a=0 := le_antisymm (le_of_not_gt H) A0
      simp [E]
  have Z01 : (1-a)*b*gridObjective S.card r p (((q:ℝ)+1)/2)=0 := by
    by_cases H : 0<b
    · have E := Z 0 1 (by decide) (by decide) (by simpa using P01 H)
      simpa using congrArg (fun x => (1-a)*b*x) E
    · have E : b=0 := le_antisymm (le_of_not_gt H) B0
      simp [E]
  have Z11 : a*b*gridObjective S.card r ((p:ℝ)+1) (((q:ℝ)+1)/2)=0 := by
    by_cases H : 0<a
    · by_cases J : 0<b
      · have E := Z 1 1 (by decide) (by decide) (P11 H J)
        simpa using congrArg (fun x => a*b*x) E
      · have E : b=0 := le_antisymm (le_of_not_gt J) B0
        simp [E]
    · have E : a=0 := le_antisymm (le_of_not_gt H) A0
      simp [E]
  have E := grid_rectangle_interp S.card p q r a b A0 A1 B0 B1
  rw [Z00,mul_zero,Z10,Z01,Z11] at E
  have FI := F a b A0 A1 B0 B1
  have R := (grid_actual_objective S K0 _ _ r FI.1 FI.2.1 FI.2.2.1 FI.2.2.2).1 (by rw [E];norm_num)
  intro s t S0 ST
  exact (P s t S0 ST).trans R

#print axioms grid_max_cross
#print axioms grid_max_cell_fill
end
end MathProofs.DiffuseTwoSure
