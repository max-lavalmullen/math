import MathProofs.CorrelationGapBlockExcludedReduction
import MathProofs.CorrelationGapBlockCountLaw
namespace MathProofs.CorrelationGapBlockGridReduction
noncomputable section
set_option maxHeartbeats 1500000

def swap12Triple (x:Triple):Triple:=(x.2.1,x.1,x.2.2)
def swap23Triple (x:Triple):Triple:=(x.1,x.2.2,x.2.1)
def sortOfTriple (x:Triple):Triple:=sortTriple x.1 x.2.1 x.2.2
def UnitTransfer (x y:Triple):Prop:=
  tripleSumNat x = tripleSumNat y∧tripleDist x y = 2
theorem transfer_swap12 {x y:Triple}(H:UnitTransfer x y):
    UnitTransfer (swap12Triple x) (swap12Triple y):=by
  rcases H with ⟨A,B⟩
  constructor
  · simpa [swap12Triple,tripleSumNat,add_comm,add_assoc] using A
  · simpa [swap12Triple,tripleDist,add_comm,add_assoc] using B
theorem transfer_swap23 {x y:Triple}(H:UnitTransfer x y):
    UnitTransfer (swap23Triple x) (swap23Triple y):=by
  rcases H with ⟨A,B⟩
  constructor
  · simpa [swap23Triple,tripleSumNat,add_comm,add_left_comm,add_assoc] using A
  · simpa [swap23Triple,tripleDist,add_comm,add_left_comm,add_assoc] using B

private theorem unit_totals (i j k a b c p q r s t u:ℕ)
    (A:i+j+k=a+b+c)(B:p+s+q+t+r+u=2)
    (I:i+s=a+p)(J:j+t=b+q)(K:k+u=c+r):
    p+q+r=1∧s+t+u=1:=by omega
private theorem sub_balance (i a:ℕ):i+(a-i)=a+(i-a):=by omega
private theorem one_choices (a b c:ℕ)(H:a+b+c=1):
    (a=1∧b=0∧c=0)∨(a=0∧b=1∧c=0)∨(a=0∧b=0∧c=1):=by omega
private theorem sub_one_eq {i a:ℕ}(H:i-a=1):i=a+1:=by omega
private theorem sub_dec_eq {i a:ℕ}(H:a-i=1):0<a∧i=a-1:=by omega
private theorem sub_both_zero {i a:ℕ}(H:i-a=0)(K:a-i=0):i=a:=by omega
private theorem sub_one_incompat {i a:ℕ}(H:i-a=1)(K:a-i=1):False:=by omega
theorem unit_transfer_cases (i j k a b c:ℕ)(H:UnitTransfer (i,j,k) (a,b,c)):
    (0 < a∧i = a - 1∧j = b + 1∧k = c)∨
    (0 < a∧i = a - 1∧j = b∧k = c + 1)∨
    (0 < b∧i = a + 1∧j = b - 1∧k = c)∨
    (0 < b∧i = a∧j = b - 1∧k = c + 1)∨
    (0 < c∧i = a + 1∧j = b∧k = c - 1)∨
    (0 < c∧i = a∧j = b + 1∧k = c - 1):=by
  rcases H with ⟨A,B⟩
  change i+j+k=a+b+c at A
  change Nat.dist i a+Nat.dist j b+Nat.dist k c=2 at B
  unfold Nat.dist at B
  have B':(i-a)+(a-i)+(j-b)+(b-j)+(k-c)+(c-k)=2:=by
    simpa [add_assoc] using B
  have ⟨P,N⟩:=unit_totals i j k a b c (i-a) (j-b) (k-c) (a-i) (b-j) (c-k) A B'
    (sub_balance i a) (sub_balance j b) (sub_balance k c)
  rcases one_choices _ _ _ P with ⟨I,J,K⟩|⟨I,J,K⟩|⟨I,J,K⟩ <;>
    rcases one_choices _ _ _ N with ⟨U,V,W⟩|⟨U,V,W⟩|⟨U,V,W⟩
  · exact (sub_one_incompat I U).elim
  · exact Or.inr (Or.inr (Or.inl ⟨(sub_dec_eq V).1,sub_one_eq I,(sub_dec_eq V).2,sub_both_zero K W⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(sub_dec_eq W).1,sub_one_eq I,sub_both_zero J V,(sub_dec_eq W).2⟩))))
  · exact Or.inl ⟨(sub_dec_eq U).1,(sub_dec_eq U).2,sub_one_eq J,sub_both_zero K W⟩
  · exact (sub_one_incompat J V).elim
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(sub_dec_eq W).1,sub_both_zero I U,sub_one_eq J,(sub_dec_eq W).2⟩))))
  · exact Or.inr (Or.inl ⟨(sub_dec_eq U).1,(sub_dec_eq U).2,sub_both_zero J V,sub_one_eq K⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨(sub_dec_eq V).1,sub_both_zero I U,(sub_dec_eq V).2,sub_one_eq K⟩)))
  · exact (sub_one_incompat K W).elim
theorem sorted_transfer_pair {L:ℕ}{F:Triple→Prop}(S:SymForbidden F)(a b c d e:ℝ)
    (x y:Triple)(hx:x∈grid L)(hF:¬F x)(H:UnitTransfer x y):
    ∃x',x'∈grid L∧¬F x'∧UnitTransfer x' (sortOfTriple y)∧
      val a b c d e x'=val a b c d e x:=by
  have P12:∀x:Triple,x∈grid L→¬F x→
      swap12Triple x∈grid L∧¬F (swap12Triple x)∧val a b c d e (swap12Triple x)=val a b c d e x:=by
    rintro ⟨i,j,k⟩ h n
    have B:=mem_grid.mp h
    exact ⟨mem_grid.mpr (by change j ≤ L ∧ i ≤ L ∧ k ≤ L;omega),fun K=>n ((S.swap12 i j k).mpr K),poly_swap12 _ _ _ _ _ _ _ _⟩
  have P23:∀x:Triple,x∈grid L→¬F x→
      swap23Triple x∈grid L∧¬F (swap23Triple x)∧val a b c d e (swap23Triple x)=val a b c d e x:=by
    rintro ⟨i,j,k⟩ h n
    have B:=mem_grid.mp h
    exact ⟨mem_grid.mpr (by change i ≤ L ∧ k ≤ L ∧ j ≤ L;omega),fun K=>n ((S.swap23 i j k).mpr K),poly_swap23 _ _ _ _ _ _ _ _⟩
  obtain ⟨i,j,k⟩:=y
  by_cases ij:i ≤ j
  · by_cases jk:j ≤ k
    · exact ⟨x,hx,hF,by simpa [sortOfTriple,sortTriple,ij,jk] using H,rfl⟩
    · by_cases ik:i ≤ k
      · have P:=P23 x hx hF
        exact ⟨swap23Triple x,P.1,P.2.1,by simpa [sortOfTriple,sortTriple,ij,jk,ik,swap23Triple] using transfer_swap23 H,P.2.2⟩
      · have P:=P23 x hx hF
        have Q:=P12 (swap23Triple x) P.1 P.2.1
        exact ⟨swap12Triple (swap23Triple x),Q.1,Q.2.1,by simpa [sortOfTriple,sortTriple,ij,jk,ik,swap12Triple,swap23Triple] using transfer_swap12 (transfer_swap23 H),Q.2.2.trans P.2.2⟩
  · by_cases ik:i ≤ k
    · have P:=P12 x hx hF
      exact ⟨swap12Triple x,P.1,P.2.1,by simpa [sortOfTriple,sortTriple,ij,ik,swap12Triple] using transfer_swap12 H,P.2.2⟩
    · by_cases jk:j ≤ k
      · have P:=P12 x hx hF
        have Q:=P23 (swap12Triple x) P.1 P.2.1
        exact ⟨swap23Triple (swap12Triple x),Q.1,Q.2.1,by simpa [sortOfTriple,sortTriple,ij,ik,jk,swap12Triple,swap23Triple] using transfer_swap23 (transfer_swap12 H),Q.2.2.trans P.2.2⟩
      · have P:=P12 x hx hF
        have Q:=P23 (swap12Triple x) P.1 P.2.1
        have R:=P12 (swap23Triple (swap12Triple x)) Q.1 Q.2.1
        exact ⟨swap12Triple (swap23Triple (swap12Triple x)),R.1,R.2.1,by simpa [sortOfTriple,sortTriple,ij,ik,jk,swap12Triple,swap23Triple] using transfer_swap12 (transfer_swap23 (transfer_swap12 H)),R.2.2.trans (Q.2.2.trans P.2.2)⟩
theorem sortTriple_swap12 (i j k:ℕ):sortTriple j i k = sortTriple i j k:=by
  unfold sortTriple;split_ifs <;> simp_all <;> omega
theorem sortTriple_swap23 (i j k:ℕ):sortTriple i k j = sortTriple i j k:=by
  unfold sortTriple;split_ifs <;> simp_all <;> omega
def forbiddenTypes (roots:List Triple)(x:Triple):Prop:=sortOfTriple x∈roots
theorem forbiddenTypes_sym (roots:List Triple):SymForbidden (forbiddenTypes roots):=by
  constructor
  · intro i j k;unfold forbiddenTypes sortOfTriple;simp [sortTriple_swap12]
  · intro i j k;unfold forbiddenTypes sortOfTriple;simp [sortTriple_swap23]
theorem neighbor_check_sufficient {L:ℕ}(roots:List Triple)(z:Coeff)
    (H:∀y∈roots,∀x:Triple,x∈grid L→¬forbiddenTypes roots x→UnitTransfer x y→
          0 ≤ val z.a z.b z.c z.d z.e x)
    (x:Triple)(hx:x∈grid L)(N:¬forbiddenTypes roots x)
    (near:nearForbidden L (forbiddenTypes roots) x):
    0 ≤ val z.a z.b z.c z.d z.e x:=by
  obtain ⟨y,hy,F,T,D⟩:=near
  obtain ⟨x',I,J,K,E⟩:=sorted_transfer_pair (forbiddenTypes_sym roots) z.a z.b z.c z.d z.e x y hx N ⟨T,D⟩
  exact E ▸ H (sortOfTriple y) F x' I J K
#print axioms unit_transfer_cases
#print axioms neighbor_check_sufficient
end
end MathProofs.CorrelationGapBlockGridReduction
