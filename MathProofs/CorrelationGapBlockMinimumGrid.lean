import Mathlib
namespace MathProofs.CorrelationGapBlockMinimumGrid
open Finset
noncomputable section
set_option maxHeartbeats 0

def residual (a b c d x y z : ℝ) : ℝ :=
  x*y*z-a-b*(x+y+z)-c*(x*x+y*y+z*z)-d*(x*y+y*z+z*x)

theorem swap01 (a b c d x y z:ℝ):
    residual a b c d x y z=residual a b c d y x z:=by unfold residual;ring
theorem swap12 (a b c d x y z:ℝ):
    residual a b c d x y z=residual a b c d x z y:=by unfold residual;ring

theorem balance02 (a b c d x y z:ℝ):
    residual a b c d x y z-residual a b c d (x+1) y (z-1)=
      (d-2*c-y)*(z-x-1):=by unfold residual;ring

theorem unbalance02 (a b c d x y z:ℝ):
    residual a b c d (x-1) y (z+1)-residual a b c d x y z=
      (d-2*c-y)*(z-x+1):=by unfold residual;ring

theorem boundary_average (a b c d y:ℝ):
    2*residual a b c d 0 y (y+1)-
      (residual a b c d 0 y y+residual a b c d 0 (y+1) (y+1))=d:=by
  unfold residual;ring

def grid (L:ℕ):Finset (ℕ×ℕ×ℕ):=
  ((range (L+1)).product ((range (L+1)).product (range (L+1)))).filter
    (fun p=>p.1≤ p.2.1∧p.2.1≤ p.2.2)

theorem mem_grid {L x y z:ℕ}: (x,y,z)∈grid L ↔ x≤ y∧y≤ z∧z≤ L:=by
  simp [grid,Finset.mem_product,Finset.mem_range]
  omega

/-- All minima may be taken on the zero balanced face or the range-one
diagonal. Choose among minimizers one with smallest first coordinate. -/
theorem grid_reduction (L:ℕ)(a b c d:ℝ)
    (hc:c≤ 0)(hd:0< d)(ht:0< d-2*c)
    (endpos:0<(L:ℝ)^2-b-2*d*L)
    (face:∀k:ℕ,k≤ L→0≤ residual a b c d 0 k k)
    (diag:∀x y z:ℕ,x≤ y→y≤ z→z≤ L→z≤ x+1→0≤ residual a b c d x y z)
    (x y z:ℕ)(xy:x≤ y)(yz:y≤ z)(zL:z≤ L):
    0≤ residual a b c d x y z:=by
  classical
  let R : ℕ×ℕ×ℕ→ℝ := fun p=>residual a b c d p.1 p.2.1 p.2.2
  have ne:(grid L).Nonempty:=⟨(0,0,0),mem_grid.mpr (by omega)⟩
  obtain ⟨p,hp,H⟩:=Finset.exists_min_image (grid L) R ne
  let mins:Finset (ℕ×ℕ×ℕ):=(grid L).filter (fun q=>R q=R p)
  have ne':mins.Nonempty:=⟨p,by simp [mins,hp]⟩
  obtain ⟨q,hq,Q⟩:=Finset.exists_min_image mins Prod.fst ne'
  have hq':q∈grid L∧R q=R p:=by simpa [mins] using hq
  have allmin:∀r∈grid L,R q≤ R r:=by intro r hr;rw [hq'.2];exact H r hr
  have firstmin:∀r∈grid L,R r≤ R q→q.1≤ r.1:=by
    intro r hr h
    apply Q r
    simp [mins,hr,le_antisymm h (allmin r hr),hq'.2]
  rcases q with ⟨i,j,k⟩
  obtain ⟨ij,jk,kL⟩:=mem_grid.mp hq'.1
  change ∀r∈grid L,residual a b c d i j k≤ R r at allmin
  change ∀r∈grid L,R r≤ R (i,j,k)→i≤ r.1 at firstmin
  have min_nonneg:0≤ residual a b c d i j k:=by
    by_cases I:i=0
    · subst i
      by_cases J:j=k
      · subst k;simpa using face j (by omega)
      · have J':j< k:=by omega
        by_cases K:k=j+1
        · subst k
          have H1:=allmin (0,j,j) (mem_grid.mpr (by omega))
          have H2:=allmin (0,j+1,j+1) (mem_grid.mpr (by omega))
          dsimp [R] at H1 H2
          push_cast at H1 H2
          have E:=boundary_average a b c d j
          norm_num at H1 H2
          linarith only [H1,H2,E,hd]
        · have K':j+1≤ k-1:=by omega
          have H1:=allmin (0,j+1,k-1) (mem_grid.mpr (by omega))
          dsimp [R] at H1
          rw [Nat.cast_add,Nat.cast_sub (by omega:1≤ k)] at H1
          have E:=balance02 a b c d j 0 k
          rw [swap01 a b c d j 0 k,swap01 a b c d (j+1) 0 (k-1)] at E
          have hdiff:0<(k:ℝ)-j-1:=by
            have H:(j:ℝ)+1< k:=by exact_mod_cast (show j+1< k by omega)
            linarith
          have P:=mul_pos ht hdiff
          norm_num at H1 E
          linarith
    · by_cases B:k ≤ i+1
      · exact diag i j k ij jk kL B
      · have gap:0<(k:ℝ)-i-1:=by
          have H:(i:ℝ)+1< k:=by exact_mod_cast (show i+1< k by omega)
          linarith
        by_cases C:(j:ℝ)< d-2*c
        · have E:=balance02 a b c d i j k
          have P:=mul_pos (sub_pos.mpr C) gap
          by_cases A:i=j
          · subst j
            have Z:=allmin (i,i+1,k-1) (mem_grid.mpr (by omega))
            dsimp [R] at Z
            rw [Nat.cast_add,Nat.cast_sub (by omega:1≤ k)] at Z
            rw [swap01 a b c d (i+1) i (k-1)] at E
            norm_num at Z E
            linarith
          · by_cases A':j=k
            · subst k
              have Z:=allmin (i+1,j-1,j) (mem_grid.mpr (by omega))
              dsimp [R] at Z
              rw [Nat.cast_add,Nat.cast_sub (by omega:1≤ j)] at Z
              rw [swap12 a b c d (i+1) j (j-1)] at E
              norm_num at Z E
              linarith
            · have Z:=allmin (i+1,j,k-1) (mem_grid.mpr (by omega))
              dsimp [R] at Z
              rw [Nat.cast_add,Nat.cast_sub (by omega:1≤ k)] at Z
              norm_num at Z E
              linarith
        · have Y:d-2*c≤ j:=le_of_not_gt C
          by_cases K:k< L
          · have E:=unbalance02 a b c d i j k
            have P:=mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr Y) (by linarith : 0≤(k:ℝ)-i+1)
            have Z:R (i-1,j,k+1)≤ R (i,j,k):=by
              dsimp [R]
              rw [Nat.cast_sub (by omega:1≤ i),Nat.cast_add]
              norm_num
              linarith
            have F:=firstmin (i-1,j,k+1) (mem_grid.mpr (by omega)) Z
            omega
          · have K':k=L:=by omega
            subst k
            by_cases J:j< L
            · have E:=unbalance02 a b c d i L j
              have HYL:(j:ℝ)≤ L:=by exact_mod_cast jk
              have HIJ:(i:ℝ)≤ j:=by exact_mod_cast ij
              have P:=mul_nonpos_of_nonpos_of_nonneg (by linarith : d-2*c-(L:ℝ)≤ 0) (by linarith : 0≤(j:ℝ)-i+1)
              rw [swap12 a b c d (i-1) L (j+1),swap12 a b c d i L j] at E
              have Z:R (i-1,j+1,L)≤ R (i,j,L):=by
                dsimp [R]
                rw [Nat.cast_sub (by omega:1≤ i),Nat.cast_add]
                norm_num
                linarith
              have F:=firstmin (i-1,j+1,L) (mem_grid.mpr (by omega)) Z
              omega
            · have J':j=L:=by omega
              subst j
              have Z:=allmin (0,L,L) (mem_grid.mpr (by omega))
              dsimp [R] at Z
              have E:residual a b c d i L L-residual a b c d 0 L L=
                  (i:ℝ)*((L:ℝ)^2-b-2*d*L-c*i):=by unfold residual;ring
              have iPos:0<(i:ℝ):=by exact_mod_cast (show 0 < i by omega)
              have P:=mul_pos iPos (by nlinarith [mul_nonpos_of_nonpos_of_nonneg hc iPos.le] : 0<(L:ℝ)^2-b-2*d*L-c*i)
              norm_num at Z
              linarith only [Z,E,P]
  have T:=allmin (x,y,z) (mem_grid.mpr ⟨xy,yz,zL⟩)
  dsimp [R] at T
  linarith

#print axioms grid_reduction
end
end MathProofs.CorrelationGapBlockMinimumGrid
