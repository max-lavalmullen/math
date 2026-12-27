import MathProofs.CorrelationGapBlockDiametralMixtures
namespace MathProofs.DiametralMixtures
open Finset
noncomputable section
set_option maxHeartbeats 600000
variable {α ι:Type*} [Fintype α] [Fintype ι] [DecidableEq ι]

theorem score_flip (s:α→Bool)(p q:α→ℝ):
    score (fun x=> !(s x)) q p=score s p q:=by
  unfold score
  congr 1
  apply sum_congr rfl
  intro i _
  cases E:s i <;> simp [sg,E] <;> ring

/-- A sole compatible complete bipartite graph of diameter edges forces
the positively weighted vertices to lie in its two opposite sides. -/
theorem single_rectangle_mixture_iff (P:ι→α→ℝ)(a b:ι→ℝ)
    (an:∀i,0  ≤  a i)(bn:∀i,0  ≤  b i)(asum:∑i,a i=1)(bsum:∑i,b i=1)
    (D:ℝ)(A B:Finset ι)(disj:Disjoint A B)
    (upper:∀i j,tv (P i) (P j)  ≤  D)
    (edges:∀i j,tv (P i) (P j)=D↔(i∈A∧j∈B)∨(i∈B∧j∈A))
    (s:α→Bool)(signed:∀i∈A,∀j∈B,score s (P i) (P j)=D):
    tv (mix P a) (mix P b)=D ↔
      ((∀i,0 < a i→i∈A)∧(∀j,0 < b j→j∈B))∨
      ((∀i,0 < a i→i∈B)∧(∀j,0 < b j→j∈A)):=by
  constructor
  · intro E
    obtain ⟨sig,S⟩:=(diameter_mixture_iff P P a b an bn asum bsum D upper).mp E
    have H(i j:ι)(ai:0 < a i)(bj:0 < b j):(i∈A∧j∈B)∨(i∈B∧j∈A):=by
      apply (edges i j).mp
      apply le_antisymm (upper i j)
      rw [←S i j ai bj]
      exact score_bound _ _ _
    have ap:∃i,0 < a i:=by
      by_contra N
      push_neg at N
      have Z:∀i,a i=0:=fun i=>le_antisymm (N i) (an i)
      simp [Z] at asum
    have bp:∃i,0 < b i:=by
      by_contra N
      push_neg at N
      have Z:∀i,b i=0:=fun i=>le_antisymm (N i) (bn i)
      simp [Z] at bsum
    obtain ⟨i,ai⟩:=ap
    obtain ⟨j,bj⟩:=bp
    rcases H i j ai bj with ⟨ia,jb⟩|⟨ib,ja⟩
    · left
      constructor
      · intro u au
        rcases H u j au bj with h|h
        · exact h.1
        · exact False.elim (Finset.disjoint_left.mp disj h.2 jb)
      · intro v bv
        rcases H i v ai bv with h|h
        · exact h.2
        · exact False.elim (Finset.disjoint_left.mp disj ia h.1)
    · right
      constructor
      · intro u au
        rcases H u j au bj with h|h
        · exact False.elim (Finset.disjoint_left.mp disj ja h.2)
        · exact h.1
      · intro v bv
        rcases H i v ai bv with h|h
        · exact False.elim (Finset.disjoint_left.mp disj h.1 ib)
        · exact h.2
  · rintro (⟨H,K⟩|⟨H,K⟩)
    · apply (diameter_mixture_iff P P a b an bn asum bsum D upper).mpr
      exact ⟨s,fun i j ai bj=>signed i (H i ai) j (K j bj)⟩
    · apply (diameter_mixture_iff P P a b an bn asum bsum D upper).mpr
      refine ⟨fun x=> !(s x),?_⟩
      intro i j ai bj
      rw [score_flip]
      exact signed j (K j bj) i (H i ai)

/-- Pairwise upper bounds survive arbitrary convex mixtures. -/
theorem mixture_tv_upper (P:ι→α→ℝ)(a b:ι→ℝ)
    (an:∀i,0  ≤  a i)(bn:∀i,0  ≤  b i)(asum:∑i,a i=1)(bsum:∑i,b i=1)
    (D:ℝ)(bound:∀i j,tv (P i) (P j) ≤ D):
    tv (mix P a) (mix P b) ≤ D:=by
  obtain ⟨s,S⟩:=score_attain (mix P a) (mix P b)
  rw [←S,score_mix s P P a b asum bsum]
  calc
    _  ≤  ∑i,∑j,a i*b j*D:=by
      apply sum_le_sum
      intro i _
      apply sum_le_sum
      intro j _
      exact mul_le_mul_of_nonneg_left ((score_bound s (P i) (P j)).trans (bound i j)) (mul_nonneg (an i) (bn j))
    _ = D:=by
      simp_rw [show ∀i j,a i*b j*D=a i*(b j*D) by intro i j;ring,←mul_sum,←sum_mul,asum,bsum,one_mul]

/-- A mixture supported on a singleton is that vertex. -/
theorem mix_single (P:ι→α→ℝ)(a:ι→ℝ)(asum:∑i,a i=1)
    (i:ι)(zero:∀j,j≠i→a j=0):mix P a=P i:=by
  have E:a i=1:=by rw [sum_eq_single i (fun j _ h=>zero j h) (by simp)] at asum;exact asum
  funext x
  unfold mix
  rw [sum_eq_single i (fun j _ h=>by rw [zero j h,zero_mul]) (by simp),E,one_mul]

/-- A mixture supported on two distinct vertices lies on their segment. -/
theorem mix_pair (P:ι→α→ℝ)(a:ι→ℝ)(an:∀i,0 ≤ a i)(asum:∑i,a i=1)
    (i j:ι)(ne:i≠j)(zero:∀k,k≠i→k≠j→a k=0):
    ∃t:ℝ,0 ≤ t∧t ≤ 1∧mix P a=fun x=>(1-t)*P i x+t*P j x:=by
  classical
  have A:∑k∈({i,j}:Finset ι),a k=1:=by
    rw [sum_subset (subset_univ _) (fun k _ h=>by
      have K:k≠i∧k≠j:=by simpa using h
      exact zero k K.1 K.2),asum]
  rw [sum_pair ne] at A
  refine ⟨a j,an j,by linarith [an i],?_⟩
  funext x
  unfold mix
  rw [←sum_subset (s₁:=({i,j}:Finset ι)) (subset_univ _) (fun k _ h=>by
    have K:k≠i∧k≠j:=by simpa using h
    rw [zero k K.1 K.2,zero_mul]),sum_pair ne]
  rw [show a i=1-a j by linarith]

#print axioms mixture_tv_upper
#print axioms mix_single
#print axioms mix_pair
#print axioms score_flip
#print axioms single_rectangle_mixture_iff
end
end MathProofs.DiametralMixtures
