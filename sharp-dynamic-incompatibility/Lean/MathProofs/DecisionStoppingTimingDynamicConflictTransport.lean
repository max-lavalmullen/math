import MathProofs.DecisionStoppingTimingDynamicConflictSharp
namespace DecisionStoppingTiming.DynamicConflict
noncomputable section
open Finset

def genRow (a x c h z:ℝ):ℝ :=
  max 0 (max (min a x-z-c*(a+x)) ((1-h)*x-h*z-c*(a+x)-(x-min a x)))

theorem gen_nonneg (a x c h z:ℝ):0 ≤ genRow a x c h z:=le_max_left _ _
theorem gen_stop2 (a x c h z:ℝ):min a x-z-c*(a+x) ≤ genRow a x c h z:=
  (le_max_left _ _).trans (le_max_right _ _)
theorem gen_stop3 (a x c h z:ℝ):(1-h)*x-h*z-c*(a+x)-(x-min a x) ≤ genRow a x c h z:=
  (le_max_right _ _).trans (le_max_right _ _)
theorem gen_donor (a x c h z:ℝ) (AX:x ≤ a) :
    genRow a x c h z=row x (a+x) c h z:=by
  unfold genRow row
  rw [min_eq_right AX,sub_self,sub_zero]

theorem gen_antitone (a x c h:ℝ) (H:0 ≤ h):Antitone (genRow a x c h):=by
  intro r s L
  unfold genRow
  apply max_le_max le_rfl
  apply max_le_max
  · linarith
  · nlinarith [mul_nonneg H (sub_nonneg.mpr L)]

theorem gen_receiver_active (a x c h z w:ℝ) (H: h ≤ 1) (L:z ≤ w)
    (G:0<genRow a x c h w):
    genRow a x c h w+h*(w-z) ≤ genRow a x c h z:=by
  rcases le_total (min a x-w-c*(a+x))
      ((1-h)*x-h*w-c*(a+x)-(x-min a x)) with U|U
  · have E:genRow a x c h w=(1-h)*x-h*w-c*(a+x)-(x-min a x):=by
      unfold genRow at G ⊢
      rw [max_eq_right U] at G ⊢
      have P:0 ≤ (1-h)*x-h*w-c*(a+x)-(x-min a x):=by
        by_contra V
        rw [max_eq_left (le_of_not_ge V)] at G
        linarith
      rw [max_eq_right P]
    rw [E];nlinarith only [gen_stop3 a x c h z]
  · have E:genRow a x c h w=min a x-w-c*(a+x):=by
      unfold genRow at G ⊢
      rw [max_eq_left U] at G ⊢
      have P:0 ≤ min a x-w-c*(a+x):=by
        by_contra V
        rw [max_eq_left (le_of_not_ge V)] at G
        linarith
      rw [max_eq_right P]
    rw [E]
    nlinarith only [gen_stop2 a x c h z,mul_nonneg (sub_nonneg.mpr H) (sub_nonneg.mpr L)]

theorem gen_donor_decline (a x c h z w:ℝ) (X:0≤x) (C:0≤c*(a+x))
    (H:0≤h) (L:x≤w) (U:w≤z) (Z:z≤a):
    genRow a x c h w-genRow a x c h z≤h*(z-w):=by
  have AX:x≤a:=L.trans (U.trans Z)
  rw [gen_donor _ _ _ _ _ AX,gen_donor _ _ _ _ _ AX,row_ge _ _ _ _ _ L C,row_ge _ _ _ _ _ (L.trans U) C]
  rcases le_total ((1-h)*x-h*w-c*(a+x)) 0 with V|V
  · rw [max_eq_left V]
    have J:=le_max_left (0:ℝ) ((1-h)*x-h*z-c*(a+x))
    nlinarith only [J,mul_nonneg H (sub_nonneg.mpr U)]
  · rw [max_eq_right V]
    nlinarith only [le_max_right (0:ℝ) ((1-h)*x-h*z-c*(a+x))]

theorem gen_donor_level (a x c h z w:ℝ) (C:0≤c*(a+x)) (H:0≤h)
    (L:x≤w) (U:w≤z) (Z:z≤a) (P:0<genRow a x c h w):
    genRow a x c h w-genRow a x c h z≤(1-2*h)*x-c*(a+x):=by
  have AX:x≤a:=L.trans (U.trans Z)
  rw [gen_donor _ _ _ _ _ AX,row_ge _ _ _ _ _ L C] at P ⊢
  have V:0≤(1-h)*x-h*w-c*(a+x):=by
    by_contra J;rw [max_eq_left (le_of_not_ge J)] at P;linarith
  rw [max_eq_right V]
  nlinarith only [gen_nonneg a x c h z,mul_nonneg H (sub_nonneg.mpr L)]

theorem gen_bellman (a x c h z:ℝ) (C:0≤c*(a+x)):
    max (max a x) ((a-z)+max (max z x) ((1-h)*(z+x))-c*(a+x))-max a x =
      genRow a x c h z:=by
  have AX:a+x=max a x+min a x:=by rcases le_total a x with L|L <;> simp [max_eq_left,max_eq_right,min_eq_left,min_eq_right,L] <;> ring
  unfold genRow
  rw [←max_sub_sub_right,sub_self]
  have E:((a-z)+max (max z x) ((1-h)*(z+x))-c*(a+x)-max a x)=
      max (max (a-max a x-c*(a+x)) (min a x-z-c*(a+x)))
        ((1-h)*x-h*z-c*(a+x)-(x-min a x)):=by
    rw [←max_add_add_left,←max_sub_sub_right,←max_sub_sub_right]
    rw [←max_add_add_left,←max_sub_sub_right,←max_sub_sub_right]
    congr 1
    · congr 1 <;> linarith only [AX]
    · nlinarith only [AX]
  rw [E, max_assoc]
  have J:a-max a x-c*(a+x)≤0:=by linarith [le_max_left a x]
  rw [←max_assoc,max_eq_left J]

end
end DecisionStoppingTiming.DynamicConflict
