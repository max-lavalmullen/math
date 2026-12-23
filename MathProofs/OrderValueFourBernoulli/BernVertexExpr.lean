import MathProofs.OrderValueFourOfferElevenPoint
namespace OrderValue
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

/-- A stopping expression whose stage label occurs at most once along each
branch. A fixed branch policy makes it separately affine, and the unconstrained
maximum makes it separately convex on the parameter cube. -/
inductive BernExpr where
 | zero
 | add (a b : BernExpr)
 | divN (a : BernExpr) (d : Nat)
 | stage (i : Fin 4) (slot : Nat) (a : BernExpr)

def BernExpr.vars : BernExpr → Finset (Fin 4)
 | .zero => ∅
 | .add a b => a.vars ∪ b.vars
 | .divN a _ => a.vars
 | .stage i _ a => insert i a.vars

def BernExpr.valid : BernExpr → Bool
 | .zero => true
 | .add a b => a.valid && b.valid
 | .divN a _ => a.valid
 | .stage i _ a => a.valid && decide (i ∉ a.vars)

def bernMix (w a b : ℝ) : ℝ := (1-w)*a+w*b

def bernStageChoice (s t : ℝ) (policy : Option Bool) : ℝ :=
 match policy with
 | none => max t (1+(1-s)*t)
 | some false => t
 | some true => 1+(1-s)*t

def BernExpr.eval (v : Fin 4→ℝ) (policy : Nat→Option Bool) : BernExpr → ℝ
 | .zero => 0
 | .add a b => a.eval v policy+b.eval v policy
 | .divN a d => a.eval v policy/((d+1:Nat):ℝ)
 | .stage i k a => bernStageChoice (v i) (a.eval v policy) (policy k)

theorem bernStageChoice_le (s t : ℝ) (b : Bool) :
 bernStageChoice s t (some b)≤bernStageChoice s t none := by
 cases b <;> simp [bernStageChoice,le_max_left,le_max_right]

theorem bernStageChoice_mono {s t u : ℝ} (hs : s≤1) (h : t≤u) (b : Option Bool) :
 bernStageChoice s t b≤bernStageChoice s u b := by
 have a := add_le_add_left (mul_le_mul_of_nonneg_left h (sub_nonneg.2 hs)) 1
 cases b with
 | none => exact max_le_max h a
 | some b => cases b <;> assumption

theorem bernStage_mix_fixed (s a b w : ℝ) (c : Bool) :
 bernStageChoice s (bernMix w a b) (some c)=
 bernMix w (bernStageChoice s a (some c)) (bernStageChoice s b (some c)) := by
 cases c <;> simp [bernStageChoice,bernMix] <;> ring

theorem bernStage_mix_param_fixed (s t u w : ℝ) (c : Bool) :
 bernStageChoice (bernMix w s t) u (some c)=
 bernMix w (bernStageChoice s u (some c)) (bernStageChoice t u (some c)) := by
 cases c <;> simp [bernStageChoice,bernMix] <;> ring

theorem bernMix_mono {a b A B w : ℝ} (ha : a≤A) (hb : b≤B) (w0 : 0≤w) (w1 : w≤1) :
 bernMix w a b≤bernMix w A B :=
 add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.2 w1)) (mul_le_mul_of_nonneg_left hb w0)

theorem bernStage_mix (s a b w : ℝ) (w0 : 0≤w) (w1 : w≤1) :
 bernStageChoice s (bernMix w a b) none≤
 bernMix w (bernStageChoice s a none) (bernStageChoice s b none) := by
 unfold bernStageChoice
 apply max_le
 · exact bernMix_mono (le_max_left _ _) (le_max_left _ _) w0 w1
 · have E : 1+(1-s)*bernMix w a b=bernMix w (1+(1-s)*a) (1+(1-s)*b) := by unfold bernMix; ring
   rw [E]
   exact bernMix_mono (le_max_right _ _) (le_max_right _ _) w0 w1

theorem bernStage_mix_param (s t u w : ℝ) (w0 : 0≤w) (w1 : w≤1) :
 bernStageChoice (bernMix w s t) u none≤
 bernMix w (bernStageChoice s u none) (bernStageChoice t u none) := by
 unfold bernStageChoice
 apply max_le
 · calc
      u=bernMix w u u := by unfold bernMix; ring
      _≤_ := bernMix_mono (le_max_left _ _) (le_max_left _ _) w0 w1
 · have E : 1+(1-bernMix w s t)*u=bernMix w (1+(1-s)*u) (1+(1-t)*u) := by unfold bernMix; ring
   rw [E]
   exact bernMix_mono (le_max_right _ _) (le_max_right _ _) w0 w1

theorem BernExpr.eval_absent (T : BernExpr) (v : Fin 4→ℝ) (P : Nat→Option Bool)
    (j : Fin 4) (x : ℝ) (hj : j∉T.vars) :
    T.eval (Function.update v j x) P=T.eval v P := by
  induction T with
  | zero => rfl
  | add a b ha hb =>
    simp [BernExpr.vars,Finset.not_mem_union] at hj
    simp only [BernExpr.eval,ha hj.1,hb hj.2]
  | divN a d ha => exact congrArg (fun t : ℝ => t/((d+1:Nat):ℝ)) (ha hj)
  | stage i k a ha =>
    simp [BernExpr.vars,Finset.mem_insert] at hj
    simp only [BernExpr.eval,Function.update_of_ne (Ne.symm hj.1),ha hj.2]

theorem BernExpr.fixedPolicy_le (T : BernExpr) (v : Fin 4→ℝ) (P : Nat→Bool)
    (v1 : ∀ i,v i≤1) :
    T.eval v (fun k => some (P k))≤T.eval v (fun _ => none) := by
  induction T with
  | zero => exact le_rfl
  | add a b ha hb => exact add_le_add ha hb
  | divN a d ha => exact div_le_div_of_nonneg_right ha (by positivity)
  | stage i k a ha =>
    exact (bernStageChoice_mono (v1 i) ha (some (P k))).trans
      (bernStageChoice_le _ _ _)

/-- Fixed policy is affine in a single coordinate, because the stage
label is absent from all continuations below that stage. -/
theorem BernExpr.fixedPolicy_mix (T : BernExpr) (P : Nat→Bool) (ok : T.valid=true)
    (v : Fin 4→ℝ) (j : Fin 4) (a b w : ℝ) :
    T.eval (Function.update v j (bernMix w a b)) (fun k => some (P k)) =
    bernMix w (T.eval (Function.update v j a) (fun k => some (P k)))
      (T.eval (Function.update v j b) (fun k => some (P k))) := by
  induction T with
  | zero => simp [BernExpr.eval,bernMix]
  | add A B hA hB =>
    simp only [BernExpr.valid,Bool.and_eq_true] at ok
    simp only [BernExpr.eval,hA ok.1,hB ok.2]
    unfold bernMix; ring
  | divN A d hA =>
    simp only [BernExpr.eval,hA ok]
    unfold bernMix; ring
  | stage i k A hA =>
    simp only [BernExpr.valid,Bool.and_eq_true,decide_eq_true_eq] at ok
    by_cases h : i=j
    · subst i
      simp only [BernExpr.eval,Function.update_self]
      rw [A.eval_absent _ _ _ _ ok.2,A.eval_absent _ _ _ _ ok.2,A.eval_absent _ _ _ _ ok.2]
      exact bernStage_mix_param_fixed _ _ _ _ _
    · simp only [BernExpr.eval,Function.update_of_ne h,hA ok.1]
      exact bernStage_mix_fixed _ _ _ _ _

/-- Unconstrained stage maximum is convex in each coordinate on the cube. -/
theorem BernExpr.maxPolicy_mix (T : BernExpr) (ok : T.valid=true)
    (v : Fin 4→ℝ) (v1 : ∀ i,v i≤1) (j : Fin 4) (a b w : ℝ)
    (w0 : 0≤w) (w1 : w≤1) :
    T.eval (Function.update v j (bernMix w a b)) (fun _ => none) ≤
    bernMix w (T.eval (Function.update v j a) (fun _ => none))
      (T.eval (Function.update v j b) (fun _ => none)) := by
  induction T with
  | zero => simp [BernExpr.eval,bernMix]
  | add A B hA hB =>
    simp only [BernExpr.valid,Bool.and_eq_true] at ok
    simp only [BernExpr.eval]
    have HA := hA ok.1
    have HB := hB ok.2
    unfold bernMix at *
    linarith only [HA,HB]
  | divN A d hA =>
    simp only [BernExpr.eval]
    have E (a b : ℝ) : bernMix w (a/((d+1:Nat):ℝ)) (b/((d+1:Nat):ℝ)) =
        bernMix w a b/((d+1:Nat):ℝ) := by unfold bernMix; ring
    rw [E]
    exact div_le_div_of_nonneg_right (hA ok) (by positivity)
  | stage i k A hA =>
    simp only [BernExpr.valid,Bool.and_eq_true,decide_eq_true_eq] at ok
    by_cases h : i=j
    · subst i
      simp only [BernExpr.eval,Function.update_self]
      rw [A.eval_absent _ _ _ _ ok.2,A.eval_absent _ _ _ _ ok.2,A.eval_absent _ _ _ _ ok.2]
      exact bernStage_mix_param _ _ _ _ w0 w1
    · simp only [BernExpr.eval,Function.update_of_ne h]
      exact (bernStageChoice_mono (v1 i) (hA ok.1) none).trans (bernStage_mix _ _ _ _ w0 w1)

#print axioms BernExpr.eval_absent
#print axioms BernExpr.fixedPolicy_le
#print axioms BernExpr.fixedPolicy_mix
#print axioms BernExpr.maxPolicy_mix
end
end OrderValue
