import Mathlib.Tactic
namespace DecisionDispatch
open Finset
noncomputable section

/-- A one-moment finite law is bounded by the best two-point law that straddles its mean.
This is the dual product proof, avoiding an extremal-point existence argument. -/
theorem mean_hull_bound {I:Type} [Fintype I] (p x g:I→ℝ) (m B:ℝ)
    (pn:∀ i,0≤p i) (ps:∑ i,p i=1) (pm:∑ i,p i*x i=m)
    (eqB:∀ i,x i=m→g i≤B)
    (cross:∀ i j,x i<m→m<x j→
      (x j-m)*(g i-B)+(m-x i)*(g j-B)≤0):
    (∑ i,p i*g i)≤B := by
  classical
  let l:I→ℝ:=fun i=>p i*max (m-x i) 0
  let h:I→ℝ:=fun i=>p i*max (x i-m) 0
  let L:I→ℝ:=fun i=>if x i<m then p i*(g i-B) else 0
  let H:I→ℝ:=fun i=>if m<x i then p i*(g i-B) else 0
  let E:I→ℝ:=fun i=>if x i=m then p i*(g i-B) else 0
  have ln (i:I):0≤l i:=mul_nonneg (pn i) (le_max_right _ _)
  have hn (i:I):0≤h i:=mul_nonneg (pn i) (le_max_right _ _)
  have diff (i:I):l i-h i=p i*(m-x i):=by
    unfold l h
    by_cases C:x i≤m
    · rw [max_eq_left (sub_nonneg.mpr C),max_eq_right (sub_nonpos.mpr C)]
      ring
    · have D:m≤x i:=by linarith
      rw [max_eq_right (sub_nonpos.mpr D),max_eq_left (sub_nonneg.mpr D)]
      ring
  have D:(∑ i,l i)=(∑ i,h i):=by
    have A:(∑ i,l i)-(∑ i,h i)=0:=by
      rw [←sum_sub_distrib]
      simp_rw [diff,mul_sub]
      rw [sum_sub_distrib,←sum_mul,ps,one_mul,pm,sub_self]
    linarith
  have C (i j:I):h j*L i+l i*H j≤0:=by
    unfold l h L H
    by_cases a:x i<m <;> by_cases b:m<x j
    · simp only [if_pos a,if_pos b,max_eq_left (sub_nonneg.mpr a.le),max_eq_left (sub_nonneg.mpr b.le)]
      have K:=mul_nonneg (pn i) (pn j)
      calc
        _ = (p i*p j)*((x j-m)*(g i-B)+(m-x i)*(g j-B)):=by ring
        _≤0:=mul_nonpos_of_nonneg_of_nonpos K (cross i j a b)
    · have B':x j≤m:=by linarith
      simp [a,b,max_eq_right (sub_nonpos.mpr B')]
    · have A':m≤x i:=by linarith
      simp [a,b,max_eq_right (sub_nonpos.mpr A')]
    · simp [a,b]
  have S:(∑ i,L i)*(∑ j,h j)+(∑ i,l i)*(∑ j,H j)≤0:=by
    calc
      _ = (∑ i : I, ∑ j : I, (h j * L i + l i * H j)):=by
        rw [sum_mul,sum_mul,←sum_add_distrib]
        apply sum_congr rfl;intro i _
        rw [mul_comm (L i),sum_mul,mul_sum,←sum_add_distrib]
      _ ≤ (∑ i : I, ∑ j : I, (0 : ℝ)) :=sum_le_sum fun i _=>sum_le_sum fun j _=>C i j
      _ =0:=by simp
  rw [←D] at S
  have nonnegD:0≤∑ i,l i:=sum_nonneg fun i _=>ln i
  have T:(∑ i,L i)+(∑ i,H i)≤0:=by
    rcases eq_or_lt_of_le nonnegD with zero|pos
    · have allL (i:I):l i=0:=by
        have A:l i≤∑ j,l j:=single_le_sum (fun j _=>ln j) (mem_univ i)
        linarith [ln i]
      have allH (i:I):h i=0:=by
        have A:h i≤∑ j,h j:=single_le_sum (fun j _=>hn j) (mem_univ i)
        linarith [hn i]
      have L0 (i:I):L i=0:=by
        unfold L
        by_cases a:x i<m
        · rw [if_pos a]
          have A:=allL i
          unfold l at A
          rw [max_eq_left (sub_nonneg.mpr a.le)] at A
          have e:p i=0:=(mul_eq_zero.mp A).resolve_right (by linarith)
          rw [e,zero_mul]
        · rw [if_neg a]
      have H0 (i:I):H i=0:=by
        unfold H
        by_cases a:m<x i
        · rw [if_pos a]
          have A:=allH i
          unfold h at A
          rw [max_eq_left (sub_nonneg.mpr a.le)] at A
          have e:p i=0:=(mul_eq_zero.mp A).resolve_right (by linarith)
          rw [e,zero_mul]
        · rw [if_neg a]
      simp_rw [L0,H0,sum_const_zero,add_zero];exact le_rfl
    · have A:((∑ i,L i)+(∑ i,H i))*(∑ i,l i)≤0:=by
        calc
          _ = (∑ i,L i)*(∑ i,l i)+(∑ i,l i)*(∑ i,H i):=by ring
          _≤0:=S
      by_contra! hpos
      exact (not_lt_of_ge A) (mul_pos hpos pos)
  have En:(∑ i,E i)≤0:=sum_nonpos fun i _=>by
    unfold E
    split
    · rename_i hi
      exact mul_nonpos_of_nonneg_of_nonpos (pn i) (sub_nonpos.mpr (eqB i hi))
    · exact le_rfl
  have identity (i:I):p i*(g i-B)=L i+H i+E i:=by
    unfold L H E
    rcases lt_trichotomy (x i) m with a|a|a
    · simp [a,ne_of_lt a,not_lt_of_ge a.le]
    · simp [a]
    · simp [a,ne_of_gt a,not_lt_of_ge a.le]
  have Z:(∑ i,p i*(g i-B))≤0:=by
    simp_rw [identity,sum_add_distrib];linarith
  simp_rw [mul_sub] at Z
  rw [sum_sub_distrib,←sum_mul,ps,one_mul] at Z
  linarith

#print axioms mean_hull_bound
end
end DecisionDispatch
