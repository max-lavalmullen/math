import MathProofs.CorrelationGapBlockMinimumRigidityBridge
import MathProofs.CorrelationGapBlockMinimumContacts1
namespace MathProofs.CorrelationGapBlockMinimumGrid.R1
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Finset hiding expect
open Matrix
noncomputable section
set_option maxHeartbeats 0

theorem point_det (m:ℕ)(hm:2≤ m):(gridMatrix (point m hm)).det=3*(m:ℝ)*(2*m+1)*(3*m-1):=by
  have mh:1≤ m:=by omega
  rw [det4]
  simp [gridMatrix,gridFeature,point,roots,toTriple_tripleToGrid,tripleS,tripleD,tripleC,
    Nat.cast_sub mh, Nat.cast_sub (show 1≤ m*3 by omega), Nat.cast_sub (show 1≤ 3*m by omega), Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  push_cast
  ring

theorem point_det_pos (m:ℕ)(hm:2≤ m):0<(gridMatrix (point m hm)).det:=by
  rw [point_det]
  have M:2≤(m:ℝ):=by exact_mod_cast hm
  have A:0<2*(m:ℝ)-1:=by linarith
  have B:0< 3*(m:ℝ)-1:=by linarith
  positivity

theorem point_inj (m:ℕ)(hm:2≤ m):Function.Injective (point m hm):=by
  intro i j E
  have H:=congrArg toTriple E
  fin_cases i <;> fin_cases j <;> simp [point,roots,toTriple_tripleToGrid] at H ⊢ <;> omega

theorem neg_grid (m:ℕ)(hm:2≤ m)(x:SortedGrid (3*m+1)):
    (z m).R (toTriple x).1 (toTriple x).2.1 (toTriple x).2.2≤ 0:=by
  have S:=toTriple_sorted x
  have B:=toTriple_le x
  have T:=all_grid m (toTriple x).1 (toTriple x).2.1 (toTriple x).2.2 hm S.1 S.2 B.2.2
  unfold residual at T
  unfold z Coeff.R poly
  linarith only [T]

theorem contact_iff (m:ℕ)(hm:2≤ m)(x:SortedGrid (3*m+1)):
    (z m).R (toTriple x).1 (toTriple x).2.1 (toTriple x).2.2=0↔∃i,x=point m hm i:=by
  constructor
  · intro E
    have H:residual (a m) (b m) (c m) (d m) (toTriple x).1 (toTriple x).2.1 (toTriple x).2.2=0:=by
      unfold z Coeff.R poly at E
      unfold residual
      linarith only [E]
    have S:=toTriple_sorted x
    have B:=toTriple_le x
    have Z:=all_zero_contact m (toTriple x).1 (toTriple x).2.1 (toTriple x).2.2 hm S.1 S.2 B.2.2 H
    rcases Z with Z|Z|Z|Z
    · refine ⟨0,(toTriple_injective _) ?_⟩
      simp [point,roots,toTriple_tripleToGrid]
      rcases T:toTriple x with ⟨i,j,k⟩
      simp [T] at Z ⊢
      omega
    · refine ⟨1,(toTriple_injective _) ?_⟩
      simp [point,roots,toTriple_tripleToGrid]
      rcases T:toTriple x with ⟨i,j,k⟩
      simp [T] at Z ⊢
      omega
    · refine ⟨2,(toTriple_injective _) ?_⟩
      simp [point,roots,toTriple_tripleToGrid]
      rcases T:toTriple x with ⟨i,j,k⟩
      simp [T] at Z ⊢
      omega
    · refine ⟨3,(toTriple_injective _) ?_⟩
      simp [point,roots,toTriple_tripleToGrid]
      rcases T:toTriple x with ⟨i,j,k⟩
      simp [T] at Z ⊢
      omega
  · rintro ⟨i,rfl⟩
    exact contact_zero m hm i

theorem residue_rigidity (m:ℕ)(hm:2≤ m)(q:Law (Ground 3 (3*m+1)))(hq:IsPI q (fun _=>1/3)):
    expect q coverage=sharpMinValue (3*m+1)↔gridProb q=basisMass (point m hm) (weight m):=by
  have M:2≤(m:ℝ):=by exact_mod_cast hm
  have hL:0< 3*m+1:=by omega
  have H:=sharp_minimum_from_grid (3*m+1) (by omega) (z m) (by norm_num [z]) (point m hm) (weight m)
    (weight_nonneg m M) (moments m hm) (neg_grid m hm) (contact_zero m hm)
  have V:=all_sizes_minimum (3*m+1) hL
  have eqv:exactGridValue (3*m+1) (z m)=sharpMinValue (3*m+1):=by
    obtain ⟨p,hp,E⟩:=H.2
    obtain ⟨p',hp',E'⟩:=V.2
    have A:=H.1 p' hp'
    have B:=V.1 p hp
    linarith
  rw [←eqv]
  exact minimum_unique_basis hL (z m) (by norm_num [z]) (point m hm) (point_inj m hm) (point_det_pos m hm).ne'
    (weight m) (moments m hm) (neg_grid m hm) (contact_iff m hm) q hq

#print axioms residue_rigidity
end
end MathProofs.CorrelationGapBlockMinimumGrid.R1
