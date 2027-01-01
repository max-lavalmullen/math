import MathProofs.DecisionDispatchFourthLower
namespace DecisionDispatch
open Finset
noncomputable section
variable {I:Type} [Fintype I] [DecidableEq I]
/-- Three common residual nodes suffice for every finite macroscopic tail
measure with slack in its fourth-moment budget. -/
theorem residual_positive_full_range (v:ℝ) (h:1<v) (h4:v<4):
    0<residualWeight 0 1 4 1 v ∧ 0<residualWeight 1 0 4 1 v ∧
      0<residualWeight 4 0 1 1 v:=by
  unfold residualWeight
  norm_num
  constructor
  · linarith
  · constructor <;> linarith
/-- Exact interpolation with an arbitrary finite prescribed collection of
tail atoms. The distribution is linear in those masses once residual
nodes are fixed; no discretization of the moment equalities is involved. -/
theorem finite_tail_residual_law (n a b c m v w:ℝ) (T E:I→ℝ)
    (np:0<n) (en:∀ i,0≤E i) (es:∑ i,E i<1)
    (ab:a^2/n<b^2/n) (bc:b^2/n<c^2/n)
    (md:(1-∑ i,E i)*m+(∑ i,E i*(T i)^2/n)=1)
    (vd:(1-∑ i,E i)*v+(∑ i,E i*((T i)^2/n)^2)=w/n^2)
    (pa:0≤residualWeight (a^2/n) (b^2/n) (c^2/n) m v)
    (pb:0≤residualWeight (b^2/n) (a^2/n) (c^2/n) m v)
    (pc:0≤residualWeight (c^2/n) (a^2/n) (b^2/n) m v):
    ∃ p:Fin 3⊕I→ℝ,(∀ i,0≤p i)∧(∑ i,p i=1)∧(∀ i,p (Sum.inr i)=E i)∧
      (∑ i,p i*(Sum.elim (![a,b,c]) T i)^2)=n∧
      (∑ i,p i*(Sum.elim (![a,b,c]) T i)^4)=w:=by
  let A:=residualWeight (a^2/n) (b^2/n) (c^2/n) m v
  let B:=residualWeight (b^2/n) (a^2/n) (c^2/n) m v
  let C:=residualWeight (c^2/n) (a^2/n) (b^2/n) m v
  let e:=∑ i,E i
  obtain ⟨Z,M,V⟩:=residual_three_node (a^2/n) (b^2/n) (c^2/n) m v ab bc
  change A+B+C=1 at Z
  change A*(a^2/n)+B*(b^2/n)+C*(c^2/n)=m at M
  change A*(a^2/n)^2+B*(b^2/n)^2+C*(c^2/n)^2=v at V
  let p:Fin 3⊕I→ℝ:=Sum.elim (![ (1-e)*A,(1-e)*B,(1-e)*C]) E
  refine ⟨p,?_,?_,fun _=>rfl,?_,?_⟩
  · intro i;cases i with
    | inr i=>exact en i
    | inl i=>
      have Epos:0≤1-e:=by dsimp [e];linarith
      fin_cases i
      · exact mul_nonneg Epos pa
      · exact mul_nonneg Epos pb
      · exact mul_nonneg Epos pc
  · rw [Fintype.sum_sum_type,Fin.sum_univ_three]
    simp [p,e]
    linear_combination (1-(∑ i,E i))*Z
  · rw [Fintype.sum_sum_type,Fin.sum_univ_three]
    simp [p]
    have Q:(∑ i,E i*(T i)^2/n)=(∑ i,E i*(T i)^2)/n:=by rw [sum_div]
    rw [Q] at md
    field_simp [np.ne'] at M md
    dsimp [e]
    linear_combination (1-(∑ i,E i))*M+md
  · rw [Fintype.sum_sum_type,Fin.sum_univ_three]
    simp [p]
    have Q:(∑ i,E i*((T i)^2/n)^2)=(∑ i,E i*(T i)^4)/n^2:=by
      rw [sum_div]
      apply sum_congr rfl;intro i _
      rw [div_pow]
      ring
    rw [Q] at vd
    field_simp [np.ne'] at V vd
    dsimp [e]
    linear_combination (1-(∑ i,E i))*V+vd
#print axioms residual_positive_full_range
#print axioms finite_tail_residual_law
end
end DecisionDispatch
