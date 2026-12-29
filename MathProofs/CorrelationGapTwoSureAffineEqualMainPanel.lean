import MathProofs.CorrelationGapTwoSureAffineEqualMain
namespace MathProofs.TwoSureAffineEnvelope
open Finset
noncomputable section
set_option maxHeartbeats 0
variable {ι:Type*} [DecidableEq ι]

def triangularAbove (k:ℕ)(d:ℝ):ℝ:=∑m∈range (k+1),aboveSum m d
def halfAbove (k:ℕ)(d:ℝ):ℝ:=∑m∈range (k+1),((m:ℝ)+1)*max ((m:ℝ)/2-d) 0
def countNorm (k:ℕ):ℝ:=((k:ℝ)+1)*((k:ℝ)+2)

theorem countNorm_pos (k:ℕ):0<countNorm k:=by unfold countNorm;positivity

theorem weighted_base (k:ℕ)(v:ℝ):
    ∑m∈range (k+1),((m:ℝ)+1)*(2*v+(m:ℝ)/2)=countNorm k*(v+(k:ℝ)/6):=by
  induction k with
  | zero=>simp [countNorm]
  | succ k ih=>
    rw [show k+1+1=(k+1)+1 by rfl,sum_range_succ,ih]
    unfold countNorm
    push_cast
    ring

theorem eq_mean_below (m:ℕ)(q:ℝ)(M:(m:ℝ) ≤ q):eqMean m q=q+(m:ℝ)/2:=by
  rw [eq_mean_pos,pos_sum_split,above_sum_zero m q M,add_zero]
  field_simp
  ring

theorem equal_main_revealed (S:Finset ι)(u v:ℝ)(uv:u ≤ v)(V:(S.card:ℝ) ≤ v):
    subsetRevealed S (fun _:ι=>1) u v=
      (S.card:ℝ)/2+v+triangularAbove S.card (v-u)/countNorm S.card:=by
  have E:(∑m∈range (S.card+1),((m:ℝ)+1)*(eqRevealed m u v+eqRevealed m v u))=
        ∑m∈range (S.card+1),(((m:ℝ)+1)*(2*v+(m:ℝ)/2)+aboveSum m (v-u)):=by
    apply sum_congr rfl
    intro m hm
    have M:(m:ℝ) ≤ v:= (by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hm) :
        (m:ℝ) ≤ (S.card:ℝ)).trans V
    rw [(eq_lower_first m u v uv).2,eq_mean_below m v M]
    nlinarith only [eq_revealed_high_first m u v M]
  rw [equal_panel_revealed S u v,E,sum_add_distrib,weighted_base]
  unfold triangularAbove countNorm
  field_simp
  ring

theorem equal_main_hidden (S:Finset ι)(u v:ℝ)(uv:u ≤ v)(V:(S.card:ℝ) ≤ v)(D:v-u ≤ u/2):
    subsetHidden S (fun _:ι=>1) u v=
      (S.card:ℝ)/2+v+(halfAbove S.card (v-u)+triangularAbove S.card u)/countNorm S.card:=by
  have E:(∑m∈range (S.card+1),((m:ℝ)+1)*(eqHidden m u v+eqHidden m v u))=
        ∑m∈range (S.card+1),(((m:ℝ)+1)*(2*v+(m:ℝ)/2)+
          ((m:ℝ)+1)*max ((m:ℝ)/2-(v-u)) 0+aboveSum m u):=by
    apply sum_congr rfl
    intro m hm
    have M:(m:ℝ) ≤ v:= (by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hm) :
        (m:ℝ) ≤ (S.card:ℝ)).trans V
    rw [(eq_lower_first m u v uv).1,eq_mean_below m v M]
    nlinarith only [eq_hidden_high_first_main m u v D]
  rw [equal_panel_hidden S u v,E,sum_add_distrib,sum_add_distrib,weighted_base]
  unfold halfAbove triangularAbove countNorm
  field_simp
  ring

theorem equal_main_loss (S:Finset ι)(u v:ℝ)(uv:u ≤ v)(V:(S.card:ℝ) ≤ v)(D:v-u ≤ u/2):
    (subsetRevealed S (fun _:ι=>1) u v-subsetHidden S (fun _:ι=>1) u v)/
      subsetRevealed S (fun _:ι=>1) u v=
      (triangularAbove S.card (v-u)-halfAbove S.card (v-u)-triangularAbove S.card u)/
      (countNorm S.card*((S.card:ℝ)/2+v)+triangularAbove S.card (v-u)):=by
  rw [equal_main_revealed S u v uv V,equal_main_hidden S u v uv V D]
  have P:countNorm S.card≠0:=ne_of_gt (countNorm_pos _)
  have E:(S.card:ℝ)/2+v+triangularAbove S.card (v-u)/countNorm S.card=
    (countNorm S.card*((S.card:ℝ)/2+v)+triangularAbove S.card (v-u))/countNorm S.card:=by
      field_simp [P] <;> ring
  rw [E]
  have F:
      (countNorm S.card*((S.card:ℝ)/2+v)+triangularAbove S.card (v-u))/countNorm S.card-
      ((S.card:ℝ)/2+v+(halfAbove S.card (v-u)+triangularAbove S.card u)/countNorm S.card)=
      (triangularAbove S.card (v-u)-halfAbove S.card (v-u)-triangularAbove S.card u)/countNorm S.card:=by
    field_simp [P] <;> ring
  rw [F,div_div_div_cancel_right₀ P _ _]

#print axioms weighted_base
#print axioms equal_main_revealed
#print axioms equal_main_hidden
#print axioms equal_main_loss
end
end MathProofs.TwoSureAffineEnvelope
