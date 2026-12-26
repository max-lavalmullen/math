import MathProofs.CorrelationGapBlockGridActual
namespace MathProofs.CorrelationGapBlockGridReduction
noncomputable section

def intPoly (a b c d e : ℤ)(i j k:ℕ):ℤ:=
  a+b*((i:ℤ)+j+k)+c*((i:ℤ)^2+(j:ℤ)^2+(k:ℤ)^2)+
  d*((i:ℤ)*j+(j:ℤ)*k+(k:ℤ)*i)-e*(i:ℤ)*j*k

def integerCoeff (a b c d e:ℤ):Coeff:=⟨a,b,c,d,e⟩
theorem intPoly_cast (a b c d e:ℤ)(i j k:ℕ):
    (intPoly a b c d e i j k:ℝ)=(integerCoeff a b c d e).R i j k:=by
  simp [intPoly,integerCoeff,Coeff.R,poly] <;> push_cast <;> ring

def finiteCheck (L:ℕ)(a b c d e:ℤ):Prop:=
  ∀ q:Fin (L+1),
    0 ≤ intPoly a b c d e 0 0 q.val ∧
    0 ≤ intPoly a b c d e 0 L q.val ∧
    0 ≤ intPoly a b c d e L L q.val ∧
    0 ≤ intPoly a b c d e q.val q.val L ∧
    0 ≤ intPoly a b c d e q.val q.val q.val ∧
    (q.val < L→
      0 ≤ intPoly a b c d e q.val (q.val+1) L ∧
      0 ≤ intPoly a b c d e q.val q.val (q.val+1) ∧
      0 ≤ intPoly a b c d e q.val (q.val+1) (q.val+1))

instance (L:ℕ)(a b c d e:ℤ):Decidable (finiteCheck L a b c d e) := by
  unfold finiteCheck;infer_instance

theorem finiteCheck_grid (L:ℕ)(a b c d e:ℤ)(hs:2*c-d < 0)(H:finiteCheck L a b c d e):
    ∀i j k:ℕ,i ≤ L→j ≤ L→k ≤ L→0 ≤ (integerCoeff a b c d e).R i j k:=by
  have P:∀i j k:ℕ,0 ≤ intPoly a b c d e i j k→0 ≤ (integerCoeff a b c d e).R i j k:=by
    intro i j k hi;rw [←intPoly_cast];exact_mod_cast hi
  have hs':2*(c:ℝ)-d < 0:=by exact_mod_cast hs
  have E:∀ k ≤ L,0 ≤ poly a b c d e 0 0 k ∧ 0 ≤ poly a b c d e 0 L k ∧ 0 ≤ poly a b c d e L L k:=by
    intro k hk
    have V:=H ⟨k,by omega⟩
    simp only [Fin.val_mk] at V
    refine ⟨?_,?_,?_⟩
    · simpa [Coeff.R,integerCoeff] using P 0 0 k V.1
    · simpa [Coeff.R,integerCoeff] using P 0 L k V.2.1
    · exact P L L k V.2.2.1
  have F:∀ i j:ℕ,i ≤ j→j ≤ i+1→j ≤ L→0 ≤ poly a b c d e i j L:=by
    intro i j hij hj hjL
    have V:=H ⟨i,by omega⟩
    simp only [Fin.val_mk] at V
    have K:j=i ∨ j=i+1:=by omega
    rcases K with Eq|Eq
    · subst j;exact P i i L V.2.2.2.1
    · subst j;exact P i (i+1) L (V.2.2.2.2.2 (by omega)).1
  have B:∀ i j k:ℕ,i ≤ j→j ≤ k→k ≤ i+1→k ≤ L→0 ≤ poly a b c d e i j k:=by
    intro i j k hij hjk hki hk
    have V:=H ⟨i,by omega⟩
    simp only [Fin.val_mk] at V
    have K:(j=i ∧ k=i)∨(j=i ∧ k=i+1)∨(j=i+1∧k=i+1):=by omega
    rcases K with ⟨J,K⟩|⟨J,K⟩|⟨J,K⟩
    · subst j;subst k;exact P i i i V.2.2.2.2.1
    · subst j;subst k;exact P i i (i+1) (V.2.2.2.2.2 (by omega)).2.1
    · subst j;subst k;exact P i (i+1) (i+1) (V.2.2.2.2.2 (by omega)).2.2
  intro i j k hi hj hk
  exact grid_reduction hs' E F B (i,j,k) (mem_grid.mpr ⟨hi,hj,hk⟩)
#print axioms finiteCheck_grid
end
end MathProofs.CorrelationGapBlockGridReduction
