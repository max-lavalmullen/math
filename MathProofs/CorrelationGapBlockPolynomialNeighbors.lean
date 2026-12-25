import MathProofs.CorrelationGapBlockExcludedNeighbors
import MathProofs.CorrelationGapBlockPolynomialGridCert
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly
noncomputable section
set_option maxHeartbeats 1500000

abbrev PT:=ZP×ZP×ZP
def pTransfer (a b c:ZP):List PT:=
 [(dec a 1,inc b 1,c),(dec a 1,b,inc c 1),(inc a 1,dec b 1,c),
  (a,dec b 1,inc c 1),(inc a 1,b,dec c 1),(a,inc b 1,dec c 1)]
def pPerms (t:PT):List PT:=
 [(t.1,t.2.1,t.2.2),(t.1,t.2.2,t.2.1),(t.2.1,t.1,t.2.2),
  (t.2.1,t.2.2,t.1),(t.2.2,t.1,t.2.1),(t.2.2,t.2.1,t.1)]
def samePoly (a b:ZP):Bool:=nonneg (sub a b)&&nonneg (sub b a)
def samePT (a b:PT):Bool:=samePoly a.1 b.1&&samePoly a.2.1 b.2.1&&samePoly a.2.2 b.2.2
def badCoord (a L:ZP):Bool:=positive (scale (-1) a)||positive (sub a L)
def pNeighborGood (Q:PCoeff)(L:ZP)(roots:List PT)(t:PT):Bool:=
  nonneg (pR Q t.1 t.2.1 t.2.2) ||
  badCoord t.1 L || badCoord t.2.1 L || badCoord t.2.2 L ||
  (roots.flatMap pPerms).any (samePT t)
def pNeighborCheck (Q:PCoeff)(L:ZP)(roots:List PT):Bool:=
  roots.all fun t=>(pTransfer t.1 t.2.1 t.2.2).all (pNeighborGood Q L roots)
def evalPT (p:PT)(n:ℝ):ℝ×ℝ×ℝ:=(evaluate p.1 n,evaluate p.2.1 n,evaluate p.2.2 n)
def castTriple (x:Triple):ℝ×ℝ×ℝ:=(x.1,x.2.1,x.2.2)

theorem samePoly_eval {a b:ZP}{n:ℝ}(hn:0≤n)(H:samePoly a b=true):
    evaluate a n=evaluate b n:=by
  simp [samePoly] at H
  have E:=evaluate_nonneg _ n hn H.1
  have F:=evaluate_nonneg _ n hn H.2
  rw [eval_sub] at E F
  linarith
theorem samePT_eval {a b:PT}{n:ℝ}(hn:0≤n)(H:samePT a b=true):evalPT a n=evalPT b n:=by
  simp [samePT] at H
  simp [evalPT,samePoly_eval hn H.1.1,samePoly_eval hn H.1.2,samePoly_eval hn H.2]
theorem badCoord_impossible {a L:ZP}{n:ℝ}(hn:0≤n)(H:badCoord a L=true)
    (lo:0≤evaluate a n)(hi:evaluate a n≤evaluate L n):False:=by
  simp [badCoord] at H
  rcases H with H|H
  · have E:=evaluate_positive _ n hn H
    rw [eval_scale] at E
    push_cast at E
    linarith
  · have E:=evaluate_positive _ n hn H
    rw [eval_sub] at E
    linarith

theorem castTriple_injective : Function.Injective castTriple:=by
  rintro ⟨i,j,k⟩ ⟨a,b,c⟩ E
  have I:=congrArg Prod.fst E
  have J:=congrArg (fun x:ℝ×ℝ×ℝ=>x.2.1) E
  have K:=congrArg (fun x:ℝ×ℝ×ℝ=>x.2.2) E
  change (i:ℝ)=a at I
  change (j:ℝ)=b at J
  change (k:ℝ)=c at K
  have I':i=a:=by exact_mod_cast I
  have J':j=b:=by exact_mod_cast J
  have K':k=c:=by exact_mod_cast K
  simp [I',J',K']
theorem castTriple_perm_membership {roots:List Triple}{x y:Triple}
    (hy:y∈roots)(hs:y.1≤y.2.1∧y.2.1≤y.2.2)
    (E:x∈[(y.1,y.2.1,y.2.2),(y.1,y.2.2,y.2.1),(y.2.1,y.1,y.2.2),
      (y.2.1,y.2.2,y.1),(y.2.2,y.1,y.2.1),(y.2.2,y.2.1,y.1)]):
    forbiddenTypes roots x:=by
  rcases y with ⟨i,j,k⟩
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at E
  have A:sortTriple i j k=(i,j,k):=sort_triple_eq hs.1 hs.2
  have B:sortTriple j i k=(i,j,k):=(sortTriple_swap12 i j k).trans A
  have C:sortTriple i k j=(i,j,k):=(sortTriple_swap23 i j k).trans A
  have D:sortTriple j k i=(i,j,k):=(sortTriple_swap23 j i k).trans B
  have E':sortTriple k i j=(i,j,k):=(sortTriple_swap12 i k j).trans C
  have F:sortTriple k j i=(i,j,k):=(sortTriple_swap12 j k i).trans D
  rcases E with rfl|rfl|rfl|rfl|rfl|rfl <;> simpa [forbiddenTypes,sortOfTriple,A,B,C,D,E',F] using hy

theorem pPerm_eval {a y:PT}{n:ℝ}{x t:Triple}(H:a∈pPerms y)
    (E:evalPT a n=castTriple x)(T:evalPT y n=castTriple t):
    x∈[(t.1,t.2.1,t.2.2),(t.1,t.2.2,t.2.1),(t.2.1,t.1,t.2.2),
      (t.2.1,t.2.2,t.1),(t.2.2,t.1,t.2.1),(t.2.2,t.2.1,t.1)]:=by
  have A:=congrArg Prod.fst T
  have B:=congrArg (fun x:ℝ×ℝ×ℝ=>x.2.1) T
  have C:=congrArg (fun x:ℝ×ℝ×ℝ=>x.2.2) T
  change evaluate y.1 n=(t.1:ℝ) at A
  change evaluate y.2.1 n=(t.2.1:ℝ) at B
  change evaluate y.2.2 n=(t.2.2:ℝ) at C
  simp only [pPerms,List.mem_cons,List.mem_nil_iff,or_false] at H ⊢
  rcases H with rfl|rfl|rfl|rfl|rfl|rfl
  · left;apply castTriple_injective;simpa [evalPT,castTriple,A,B,C] using E.symm
  · right;left;apply castTriple_injective;simpa [evalPT,castTriple,A,B,C] using E.symm
  · right;right;left;apply castTriple_injective;simpa [evalPT,castTriple,A,B,C] using E.symm
  · right;right;right;left;apply castTriple_injective;simpa [evalPT,castTriple,A,B,C] using E.symm
  · right;right;right;right;left;apply castTriple_injective;simpa [evalPT,castTriple,A,B,C] using E.symm
  · right;right;right;right;right;apply castTriple_injective;simpa [evalPT,castTriple,A,B,C] using E.symm

theorem eval_transfer {y:PT}{n:ℝ}{x t:Triple}(E:evalPT y n=castTriple t)
    (T:UnitTransfer x t):∃a∈pTransfer y.1 y.2.1 y.2.2,evalPT a n=castTriple x:=by
  rcases x with ⟨i,j,k⟩;rcases t with ⟨a,b,c⟩
  have A:=congrArg Prod.fst E
  have B:=congrArg (fun x:ℝ×ℝ×ℝ=>x.2.1) E
  have C:=congrArg (fun x:ℝ×ℝ×ℝ=>x.2.2) E
  change evaluate y.1 n=(a:ℝ) at A
  change evaluate y.2.1 n=(b:ℝ) at B
  change evaluate y.2.2 n=(c:ℝ) at C
  rcases unit_transfer_cases i j k a b c T with ⟨P,I,J,K⟩|⟨P,I,J,K⟩|⟨P,I,J,K⟩|⟨P,I,J,K⟩|⟨P,I,J,K⟩|⟨P,I,J,K⟩
  · refine ⟨(dec y.1 1,inc y.2.1 1,y.2.2),by simp [pTransfer],?_⟩
    simp [evalPT,castTriple,eval_dec,eval_inc,A,B,C,I,J,K,Nat.cast_sub (show 1≤a from by omega)]
  · refine ⟨(dec y.1 1,y.2.1,inc y.2.2 1),by simp [pTransfer],?_⟩
    simp [evalPT,castTriple,eval_dec,eval_inc,A,B,C,I,J,K,Nat.cast_sub (show 1≤a from by omega)]
  · refine ⟨(inc y.1 1,dec y.2.1 1,y.2.2),by simp [pTransfer],?_⟩
    simp [evalPT,castTriple,eval_dec,eval_inc,A,B,C,I,J,K,Nat.cast_sub (show 1≤b from by omega)]
  · refine ⟨(y.1,dec y.2.1 1,inc y.2.2 1),by simp [pTransfer],?_⟩
    simp [evalPT,castTriple,eval_dec,eval_inc,A,B,C,I,J,K,Nat.cast_sub (show 1≤b from by omega)]
  · refine ⟨(inc y.1 1,y.2.1,dec y.2.2 1),by simp [pTransfer],?_⟩
    simp [evalPT,castTriple,eval_dec,eval_inc,A,B,C,I,J,K,Nat.cast_sub (show 1≤c from by omega)]
  · refine ⟨(y.1,inc y.2.1 1,dec y.2.2 1),by simp [pTransfer],?_⟩
    simp [evalPT,castTriple,eval_dec,eval_inc,A,B,C,I,J,K,Nat.cast_sub (show 1≤c from by omega)]

theorem pNeighbor_good_eval {Q:PCoeff}{LP:ZP}{pRoots:List PT}{t:PT}{n:ℝ}
    (hn:0≤n)(H:pNeighborGood Q LP pRoots t=true)
    {L:ℕ}(HL:evaluate LP n=L)(roots:List Triple)
    (Hr:∀y∈pRoots,∃a∈roots,evalPT y n=castTriple a)
    (HS:∀a∈roots,a.1≤a.2.1∧a.2.1≤a.2.2)
    {x:Triple}(E:evalPT t n=castTriple x)(hx:x∈grid L)(hF:¬forbiddenTypes roots x):
    0≤val (evalCoeff Q n).a (evalCoeff Q n).b (evalCoeff Q n).c (evalCoeff Q n).d (evalCoeff Q n).e x:=by
  have A:=congrArg Prod.fst E
  have B:=congrArg (fun x:ℝ×ℝ×ℝ=>x.2.1) E
  have C:=congrArg (fun x:ℝ×ℝ×ℝ=>x.2.2) E
  change evaluate t.1 n=(x.1:ℝ) at A
  change evaluate t.2.1 n=(x.2.1:ℝ) at B
  change evaluate t.2.2 n=(x.2.2:ℝ) at C
  rcases x with ⟨i,j,k⟩
  have K:=mem_grid.mp hx
  simp only [pNeighborGood,Bool.or_eq_true] at H
  rcases H with (((H|H)|H)|H)|H
  · have P:=evaluate_nonneg _ n hn H
    rw [eval_pR,A,B,C] at P
    exact P
  · exact (badCoord_impossible hn H (by rw [A];positivity) (by rw [A,HL];exact_mod_cast K.1)).elim
  · exact (badCoord_impossible hn H (by rw [B];positivity) (by rw [B,HL];exact_mod_cast K.2.1)).elim
  · exact (badCoord_impossible hn H (by rw [C];positivity) (by rw [C,HL];exact_mod_cast K.2.2)).elim
  · obtain ⟨y,hy,Hsame⟩:=List.any_eq_true.mp H
    obtain ⟨r,hr,M⟩:=List.mem_flatMap.mp hy
    obtain ⟨a,ha,EA⟩:=Hr r hr
    have V:=pPerm_eval M ((samePT_eval hn Hsame).symm.trans E) EA
    exact (hF (castTriple_perm_membership ha (HS a ha) V)).elim

theorem pNeighbor_grid {Q:PCoeff}{LP:ZP}{pr:List PT}{n:ℝ}(hn:0≤n)
    (H:pNeighborCheck Q LP pr=true){L:ℕ}(HL:evaluate LP n=L)(roots:List Triple)
    (Hr:∀y∈pr,∃a∈roots,evalPT y n=castTriple a)
    (Hp:∀a∈roots,∃y∈pr,evalPT y n=castTriple a)
    (HS:∀a∈roots,a.1≤a.2.1∧a.2.1≤a.2.2)
    (i j k:ℕ)(ij:i≤j)(jk:j≤k)(hk:k≤L)(N:¬forbiddenTypes roots (i,j,k))
    (near:nearForbidden L (forbiddenTypes roots) (i,j,k)):
    0≤(evalCoeff Q n).R i j k:=by
  apply neighbor_check_sufficient roots (evalCoeff Q n) _ (i,j,k) (mem_grid.mpr (by omega)) N near
  intro y hy x hx hF T
  obtain ⟨py,hpy,E⟩:=Hp y hy
  obtain ⟨px,hpx,Ex⟩:=eval_transfer E T
  have M:=List.all_eq_true.mp H py hpy
  exact pNeighbor_good_eval hn (List.all_eq_true.mp M px hpx) HL roots Hr HS Ex hx hF
#print axioms pNeighbor_grid
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly
