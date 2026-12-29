import MathProofs.CorrelationGapTwoSureAffineSubsetBound
namespace MathProofs.TwoSureAffineEnvelope
open Finset
noncomputable section
set_option maxHeartbeats 0
variable {ι:Type*} [DecidableEq ι]

theorem beta_count_inner (n j:ℕ)(J:j ≤ n):
    (n.choose j:ℝ)*betaWeight j (n-j)=1/((n:ℝ)+1):=by
  have N:(n.choose j:ℝ)*(j.factorial:ℝ)*((n-j).factorial:ℝ)=(n.factorial:ℝ):=by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial J
  unfold betaWeight
  rw [show j+(n-j)+1=n+1 by omega,Nat.factorial_succ]
  push_cast
  have X:(n.factorial:ℝ)≠0:=by positivity
  field_simp [X]
  have Y:=congrArg (fun x:ℝ=>x*((n:ℝ)+1)) N
  nlinarith only [Y]

theorem beta_count_outer (n j:ℕ)(J:j ≤ n):
    (n.choose j:ℝ)*betaWeight (j+1) (n-j)=
       ((j:ℝ)+1)/(((n:ℝ)+1)*((n:ℝ)+2)):=by
  have N:(n.choose j:ℝ)*(j.factorial:ℝ)*((n-j).factorial:ℝ)=(n.factorial:ℝ):=by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial J
  unfold betaWeight
  rw [show j+1+(n-j)+1=n+1+1 by omega,Nat.factorial_succ (j),Nat.factorial_succ (n+1),Nat.factorial_succ n]
  push_cast
  have X:(n.factorial:ℝ)≠0:=by positivity
  field_simp [X]
  linear_combination ((j:ℝ)+1)*((n:ℝ)+1)*((n:ℝ)+2)*N

theorem sum_inner_count (S:Finset ι)(f:ℕ→ℝ):
    (∑T∈S.powerset,permWeight S T*f T.card)=
      (∑j∈range (S.card+1),f j)/((S.card:ℝ)+1):=by
  unfold permWeight
  rw [sum_powerset_apply_card (fun j=>betaWeight j (S.card-j)*f j)]
  simp only [nsmul_eq_mul]
  rw [sum_div]
  apply sum_congr rfl
  intro j hj
  rw [←mul_assoc,beta_count_inner _ _ (Nat.lt_succ_iff.mp (mem_range.mp hj))]
  ring

theorem sum_outer_count (S:Finset ι)(f:ℕ→ℝ):
    (∑T∈S.powerset,outerWeight S T*f T.card)=
      (∑j∈range (S.card+1),((j:ℝ)+1)*f j)/(((S.card:ℝ)+1)*((S.card:ℝ)+2)):=by
  unfold outerWeight
  rw [sum_powerset_apply_card (fun j=>betaWeight (j+1) (S.card-j)*f j)]
  simp only [nsmul_eq_mul]
  rw [sum_div]
  apply sum_congr rfl
  intro j hj
  rw [←mul_assoc,beta_count_outer _ _ (Nat.lt_succ_iff.mp (mem_range.mp hj))]
  ring

def eqStage (m:ℕ)(q:ℝ)(j:ℕ):ℝ:=(m:ℝ)+max (q-j) 0
def eqMean (m:ℕ)(q:ℝ):ℝ:=(∑j∈range (m+1),eqStage m q j)/((m:ℝ)+1)
def eqHidden (m:ℕ)(q r:ℝ):ℝ:=max q (eqMean m r)
def eqRevealed (m:ℕ)(q r:ℝ):ℝ:=(∑j∈range (m+1),max q (eqStage m r j))/((m:ℝ)+1)

theorem total_one (T:Finset ι):total (fun _:ι=>1) T=(T.card:ℝ):=by
  simp [total]

theorem equal_hidden_outer (T:Finset ι)(q r:ℝ):
    hiddenOuter T (fun _:ι=>1) q r=eqHidden T.card q r:=by
  unfold hiddenOuter eqHidden eqMean
  congr 1
  have E:avg (wMask T) (stage (total (fun _:ι=>1) T) r (zMask T (fun _:ι=>1)))=
      ∑U∈T.powerset,permWeight T U*eqStage T.card r U.card:=by
    unfold avg wMask stage zMask pos eqStage
    simp_rw [total_one]
    exact Finset.sum_coe_sort T.powerset (fun U:Finset ι=>permWeight T U*((T.card:ℝ)+max (r-(U.card:ℝ)) 0))
  rw [E,sum_inner_count T (eqStage T.card r)]

theorem equal_revealed_outer (T:Finset ι)(q r:ℝ):
    revealedOuter T (fun _:ι=>1) q r=eqRevealed T.card q r:=by
  unfold revealedOuter eqRevealed
  have E:avg (wMask T) (fun U=>max q (stage (total (fun _:ι=>1) T) r (zMask T (fun _:ι=>1)) U))=
      ∑U∈T.powerset,permWeight T U*max q (eqStage T.card r U.card):=by
    unfold avg wMask stage zMask pos eqStage
    simp_rw [total_one]
    exact Finset.sum_coe_sort T.powerset (fun U:Finset ι=>permWeight T U*max q ((T.card:ℝ)+max (r-(U.card:ℝ)) 0))
  rw [E,sum_inner_count T (fun j=>max q (eqStage T.card r j))]

theorem equal_panel_hidden (S:Finset ι)(u v:ℝ):
    subsetHidden S (fun _:ι=>1) u v=(S.card:ℝ)/3+
     (∑m∈range (S.card+1),((m:ℝ)+1)*(eqHidden m u v+eqHidden m v u))/
       (((S.card:ℝ)+1)*((S.card:ℝ)+2)):=by
  unfold subsetHidden
  simp_rw [total_one,equal_hidden_outer]
  rw [sum_outer_count S (fun m=>eqHidden m u v+eqHidden m v u)]

theorem equal_panel_revealed (S:Finset ι)(u v:ℝ):
    subsetRevealed S (fun _:ι=>1) u v=(S.card:ℝ)/3+
     (∑m∈range (S.card+1),((m:ℝ)+1)*(eqRevealed m u v+eqRevealed m v u))/
       (((S.card:ℝ)+1)*((S.card:ℝ)+2)):=by
  unfold subsetRevealed
  simp_rw [total_one,equal_revealed_outer]
  rw [sum_outer_count S (fun m=>eqRevealed m u v+eqRevealed m v u)]

#print axioms beta_count_inner
#print axioms beta_count_outer
#print axioms equal_panel_hidden
#print axioms equal_panel_revealed
end
end MathProofs.TwoSureAffineEnvelope
