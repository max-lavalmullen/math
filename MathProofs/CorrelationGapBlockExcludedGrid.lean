import MathProofs.CorrelationGapBlockMinimumGrid
namespace MathProofs.CorrelationGapBlockMinimumGrid
noncomputable section
set_option maxHeartbeats 0
theorem excluded_grid_reduction (L:ℕ)(a b c d:ℝ)(excluded:ℕ×ℕ×ℕ → Prop)
    (hc:c≤ 0)(hd:0< d)(ht:0< d-2*c)
    (endpos:0<(L:ℝ)^2-b-2*d*L)
    (face:∀k:ℕ,k≤ L → ¬excluded (0,k,k) → 0≤ residual a b c d 0 k k)
    (diag:∀x y z:ℕ,x≤ y → y≤ z → z≤ L → z≤ x+1 → ¬excluded (x,y,z) → 0≤ residual a b c d x y z)
    (neighbor:∀x y z i j k:ℕ,x≤ y → y≤ z → z≤ L → ¬excluded (x,y,z) → excluded (i,j,k) → 
      x≤ i+1 → i≤ x+1 → y≤ j+1 → j≤ y+1 → z≤ k+1 → k≤ z+1 → 0≤ residual a b c d x y z)
    (x y z:ℕ)(xy:x≤ y)(yz:y≤ z)(zL:z≤ L)(out:¬excluded (x,y,z)):
    0≤ residual a b c d x y z:=by
  classical
  let R : ℕ×ℕ×ℕ → ℝ := fun p=>residual a b c d p.1 p.2.1 p.2.2
  let allowed:Finset (ℕ×ℕ×ℕ):=(grid L).filter (fun p=>¬excluded p)
  have ne:allowed.Nonempty:=⟨(x,y,z),by simp [allowed,mem_grid,xy,yz,zL,out]⟩
  obtain ⟨p,hp,H⟩:=Finset.exists_min_image allowed R ne
  let mins:Finset (ℕ×ℕ×ℕ):=allowed.filter (fun q=>R q=R p)
  have ne':mins.Nonempty:=⟨p,by simp [mins,hp]⟩
  obtain ⟨q,hq,Q⟩:=Finset.exists_min_image mins Prod.fst ne'
  have hq':q∈allowed∧R q=R p:=by simpa [mins] using hq
  have allmin:∀r∈allowed,R q≤ R r:=by intro r hr;rw [hq'.2];exact H r hr
  have firstmin:∀r∈allowed,R r≤ R q → q.1≤ r.1:=by
    intro r hr h
    apply Q r
    simp [mins,hr,le_antisymm h (allmin r hr),hq'.2]
  rcases q with ⟨i,j,k⟩
  have iq: (i,j,k)∈grid L∧¬excluded (i,j,k):=by simpa [allowed] using hq'.1
  obtain ⟨ij,jk,kL⟩:=mem_grid.mp iq.1
  have oq:=iq.2
  change ∀r∈allowed,residual a b c d i j k≤ R r at allmin
  change ∀r∈allowed,R r≤ R (i,j,k) → i≤ r.1 at firstmin
  have min_nonneg:0≤ residual a b c d i j k:=by
    by_contra neg
    push_neg at neg
    have al:∀a b c:ℕ,a≤ b → b≤ c → c≤ L → i≤ a+1 → a≤ i+1 → j≤ b+1 → b≤ j+1 → k≤ c+1 → c≤ k+1 → (a,b,c)∈allowed:=by
      intro a b c ab bc cL ia ai jb bj kc ck
      have H:¬excluded (a,b,c):=by
        intro E
        exact (not_le_of_gt neg) (neighbor i j k a b c ij jk kL oq E ia ai jb bj kc ck)
      simp [allowed,mem_grid,ab,bc,cL,H]
    by_cases I:i=0
    · subst i
      by_cases J:j=k
      · subst k
        apply (not_le_of_gt neg)
        simpa using face j (by omega) oq
      · have J':j< k:=by omega
        by_cases K:k=j+1
        · subst k
          have H1:=allmin (0,j,j) (al _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
          have H2:=allmin (0,j+1,j+1) (al _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
          dsimp [R] at H1 H2
          push_cast at H1 H2
          have E:=boundary_average a b c d j
          norm_num at H1 H2
          linarith only [H1,H2,E,hd]
        · have K':j+1≤ k-1:=by omega
          have H1:=allmin (0,j+1,k-1) (al _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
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
      · exact (not_le_of_gt neg) (diag i j k ij jk kL B oq)
      · have gap:0<(k:ℝ)-i-1:=by
          have H:(i:ℝ)+1< k:=by exact_mod_cast (show i+1< k by omega)
          linarith
        by_cases C:(j:ℝ)< d-2*c
        · have E:=balance02 a b c d i j k
          have P:=mul_pos (sub_pos.mpr C) gap
          by_cases A:i=j
          · subst j
            have Z:=allmin (i,i+1,k-1) (al _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
            dsimp [R] at Z
            rw [Nat.cast_add,Nat.cast_sub (by omega:1≤ k)] at Z
            rw [swap01 a b c d (i+1) i (k-1)] at E
            norm_num at Z E
            linarith
          · by_cases A':j=k
            · subst k
              have Z:=allmin (i+1,j-1,j) (al _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
              dsimp [R] at Z
              rw [Nat.cast_add,Nat.cast_sub (by omega:1≤ j)] at Z
              rw [swap12 a b c d (i+1) j (j-1)] at E
              norm_num at Z E
              linarith
            · have Z:=allmin (i+1,j,k-1) (al _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
              dsimp [R] at Z
              rw [Nat.cast_add,Nat.cast_sub (by omega:1≤ k)] at Z
              norm_num at Z E
              linarith
        · have Y:d-2*c≤ j:=le_of_not_gt C
          by_cases K:k< L
          · have E:=unbalance02 a b c d i j k
            have P:=mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr Y) (by linarith : 0≤ (k:ℝ)-i+1)
            have Z:R (i-1,j,k+1)≤ R (i,j,k):=by
              dsimp [R]
              rw [Nat.cast_sub (by omega:1≤ i),Nat.cast_add]
              norm_num
              linarith
            have F:=firstmin (i-1,j,k+1) (al _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) Z
            omega
          · have K':k=L:=by omega
            subst k
            by_cases J:j< L
            · have E:=unbalance02 a b c d i L j
              have HYL:(j:ℝ)≤ L:=by exact_mod_cast jk
              have HIJ:(i:ℝ)≤ j:=by exact_mod_cast ij
              have P:=mul_nonpos_of_nonpos_of_nonneg (by linarith : d-2*c-(L:ℝ)≤ 0) (by linarith : 0≤ (j:ℝ)-i+1)
              rw [swap12 a b c d (i-1) L (j+1),swap12 a b c d i L j] at E
              have Z:R (i-1,j+1,L)≤ R (i,j,L):=by
                dsimp [R]
                rw [Nat.cast_sub (by omega:1≤ i),Nat.cast_add]
                norm_num
                linarith
              have F:=firstmin (i-1,j+1,L) (al _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) Z
              omega
            · have J':j=L:=by omega
              subst j
              have Z:=allmin (i-1,L,L) (al _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
              dsimp [R] at Z
              rw [Nat.cast_sub (by omega:1≤ i)] at Z
              have E:residual a b c d i L L-residual a b c d ((i:ℝ)-1) L L=
                  (L:ℝ)^2-b-2*d*L-c*(2*i-1):=by unfold residual;ring
              have IP:0≤ 2*(i:ℝ)-1:=by
                have J:(1:ℝ)≤ i:=by exact_mod_cast (show 1≤ i by omega)
                linarith
              have P:0<(L:ℝ)^2-b-2*d*L-c*(2*i-1):=by nlinarith [mul_nonpos_of_nonpos_of_nonneg hc IP]
              push_cast at Z
              linarith only [Z,E,P]
  have T:=allmin (x,y,z) (by simp [allowed,mem_grid,xy,yz,zL,out])
  dsimp [R] at T
  linarith


#print axioms excluded_grid_reduction
end
end MathProofs.CorrelationGapBlockMinimumGrid
