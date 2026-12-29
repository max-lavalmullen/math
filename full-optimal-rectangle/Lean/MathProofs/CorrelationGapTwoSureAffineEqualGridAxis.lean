import MathProofs.CorrelationGapTwoSureAffineEqualGridThreshold
namespace MathProofs.TwoSureAffineEnvelope
open Set
noncomputable section
set_option maxHeartbeats 0

theorem axis_max_from_neighbors (f:ℕ → ℝ)(lo hi p:ℕ)
    (P:lo < p)(PH:p < hi)
    (anti:AntitoneOn (fun n=>f (n+1)-f n) (Icc lo hi))
    (L:f (p-1) ≤ f p)(R:f (p+1) ≤ f p):
    ∀q,lo ≤ q → q ≤ hi → f q ≤ f p:=by
  intro q Q QH
  by_cases Z:q ≤ p
  · have M:MonotoneOn f (Icc lo p):=by
      apply monotoneOn_of_le_succ ordConnected_Icc
      intro a _ A B
      change lo ≤ a ∧ a ≤ p at A
      change lo ≤ a+1 ∧ a+1 ≤ p at B
      have H:lo ≤ p-1:=by omega
      have J:p-1 ≤ hi:=by omega
      have P':p-1+1=p:=by omega
      have E:=anti (show a∈Icc lo hi from ⟨A.1,A.2.trans PH.le⟩)
        (show p-1∈Icc lo hi from ⟨H,J⟩) (show a ≤ p-1 by omega)
      change f (p-1+1)-f (p-1) ≤ f (a+1)-f a at E
      rw [P'] at E
      change f a ≤ f (a+1)
      linarith only [E,L]
    exact M ⟨Q,Z⟩ ⟨P.le,le_rfl⟩ Z
  · have Z':p ≤ q:=by omega
    have M:AntitoneOn f (Icc p hi):=by
      apply antitoneOn_of_succ_le ordConnected_Icc
      intro a _ A B
      change p ≤ a ∧ a ≤ hi at A
      change p ≤ a+1 ∧ a+1 ≤ hi at B
      have E:=anti (show p∈Icc lo hi from ⟨P.le,PH.le⟩)
        (show a∈Icc lo hi from ⟨P.le.trans A.1,A.2⟩) A.1
      change f (a+1)-f a ≤ f (p+1)-f p at E
      change f (a+1) ≤ f a
      linarith only [E,R]
    exact M ⟨le_rfl,PH.le⟩ ⟨Z',QH⟩ Z'

theorem tri_monotone (a b:ℕ)(H:a ≤ b):countTri a ≤ countTri b:=by
  have A:(a:ℝ) ≤ (b:ℝ):=by exact_mod_cast H
  unfold countTri
  nlinarith only [mul_nonneg (sub_nonneg.mpr A) (show 0 ≤ (a:ℝ)+(b:ℝ)+1 by positivity)]

theorem lower_axis_antitone (k:ℕ)(r D:ℝ):
    AntitoneOn (fun p:ℕ=>gridObjective k r ((p:ℝ)+1) D-gridObjective k r p D) (Icc 0 k):=by
  intro a ha b hb H
  have HA:a ≤ k:=ha.2
  have HB:b ≤ k:=hb.2
  change gridObjective k r ((b:ℝ)+1) D-gridObjective k r b D ≤ gridObjective k r ((a:ℝ)+1) D-gridObjective k r a D
  rw [grid_lower_increment k b HB r D,grid_lower_increment k a HA r D]
  exact sub_le_sub_right (tri_monotone _ _ (by omega)) _

theorem lower_axis_max (k p:ℕ)(P:0 < p)(PH:p < k)(r D:ℝ)
    (lower:countTri (k-p) ≤ r*countNorm k)(upper:r*countNorm k ≤ countTri (k-p+1)):
    ∀a:ℕ,a ≤ k → gridObjective k r a D ≤ gridObjective k r p D:=by
  let f:ℕ → ℝ:=fun n=>gridObjective k r n D
  have A:=grid_lower_increment k p PH.le r D
  have B:=grid_lower_increment k (p-1) (by omega) r D
  have C:((p-1:ℕ):ℝ)+1=(p:ℝ):=by norm_cast;omega
  rw [C,show k-(p-1)=k-p+1 by omega] at B
  have L:f (p-1) ≤ f p:=by dsimp [f];linarith only [B,upper]
  have R:f (p+1) ≤ f p:=by
    dsimp [f]
    rw [Nat.cast_add,Nat.cast_one]
    linarith only [A,lower]
  have anti:AntitoneOn (fun n=>f (n+1)-f n) (Icc 0 k):=by
    simpa only [f,Nat.cast_add,Nat.cast_one] using lower_axis_antitone k r D
  intro a AH
  exact axis_max_from_neighbors f 0 k p P PH anti L R a (Nat.zero_le _) AH

theorem gap_axis_antitone (k lo:ℕ)(L:3*k ≤ 4*lo)(r:ℝ)(R:0 ≤ r)(R1:r ≤ 1):
    AntitoneOn (fun q=>gapStep k q r) (Icc lo k):=by
  apply antitoneOn_of_succ_le ordConnected_Icc
  intro a _ A B
  change lo ≤ a ∧ a ≤ k at A
  change lo ≤ a+1 ∧ a+1 ≤ k at B
  change gapStep k (a+1) r ≤ gapStep k a r
  exact (gap_step_strict k a (by omega) (by omega) r R R1).le

theorem gap_axis_max (k lo q:ℕ)(LL:3*k ≤ 4*lo)(P:lo < q)(PH:q < k)(r U:ℝ)
    (R:0 ≤ r)(R1:r ≤ 1)(lower:gapStep k q r ≤ 0)(upper:0 ≤ gapStep k (q-1) r):
    ∀a:ℕ,lo ≤ a → a ≤ k → gridObjective k r U ((a:ℝ)/2) ≤ gridObjective k r U ((q:ℝ)/2):=by
  let f:ℕ → ℝ:=fun n=>gridObjective k r U ((n:ℝ)/2)
  have A:=grid_gap_increment k q PH.le r U
  have B:=grid_gap_increment k (q-1) (by omega) r U
  have C:((q-1:ℕ):ℝ)+1=(q:ℝ):=by norm_cast;omega
  conv at B => lhs;rw [C]
  have L:f (q-1) ≤ f q:=by dsimp [f];unfold gapStep at upper;linarith only [B,upper]
  have R':f (q+1) ≤ f q:=by
    dsimp [f]
    rw [Nat.cast_add,Nat.cast_one]
    unfold gapStep at lower
    linarith only [A,lower]
  have step (n:ℕ)(N:n ≤ k):f (n+1)-f n=gapStep k n r:=by
    dsimp [f];rw [Nat.cast_add,Nat.cast_one];exact grid_gap_increment k n N r U
  have anti:AntitoneOn (fun n=>f (n+1)-f n) (Icc lo k):=by
    intro a ha b hb H
    change f (b+1)-f b ≤ f (a+1)-f a
    rw [step a ha.2,step b hb.2]
    exact gap_axis_antitone k lo LL r R R1 ha hb H
  intro a AL AH
  exact axis_max_from_neighbors f lo k q P PH anti L R' a AL AH

/-- A grid point satisfying both threshold inequalities maximizes the
separable signed objective over the entire critical lattice rectangle. -/
theorem grid_rectangle_max (k lo p q:ℕ)(LL:3*k ≤ 4*lo)
    (P:0 < p)(PH:p < k)(Q:lo < q)(QH:q < k)(r:ℝ)(R:0 ≤ r)(R1:r ≤ 1)
    (left:countTri (k-p) ≤ r*countNorm k)(right:r*countNorm k ≤ countTri (k-p+1))
    (low:gapStep k q r ≤ 0)(high:0 ≤ gapStep k (q-1) r):
    ∀a b:ℕ,a ≤ k → lo ≤ b → b ≤ k → 
      gridObjective k r a ((b:ℝ)/2) ≤ gridObjective k r p ((q:ℝ)/2):=by
  intro a b AH BL BH
  have A:=lower_axis_max k p P PH r ((b:ℝ)/2) left right a AH
  have B:=gap_axis_max k lo q LL Q QH r p R R1 low high b BL BH
  exact A.trans B

#print axioms axis_max_from_neighbors
#print axioms lower_axis_max
#print axioms gap_axis_max
#print axioms grid_rectangle_max
end
end MathProofs.TwoSureAffineEnvelope
