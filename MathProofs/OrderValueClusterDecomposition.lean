import MathProofs.OrderValueFiniteShiftError
import MathProofs.OrderValueFiniteTangentProfile
namespace OrderValue
open Finset
noncomputable section

def labelledMass {n k:ℕ}(w:Fin n→ℝ)(L:Fin n→Option (Fin k))(i:Fin k):ℝ:=
  ∑ j,if L j=some i then w j else 0

def offMass {n k:ℕ}(w:Fin n→ℝ)(L:Fin n→Option (Fin k)):ℝ:=
  ∑ j,if L j=none then w j else 0

def normalWeight {n k:ℕ}(w:Fin n→ℝ)(L:Fin n→Option (Fin k))(i:Fin k)(j:Fin n):ℝ:=
  (if L j=some i then w j else 0)/labelledMass w L i

def normalShift {n k:ℕ}(x:Fin n→ℝ)(L:Fin n→Option (Fin k))(c:Fin k→ℝ)(e:ℝ)(i:Fin k)(j:Fin n):ℝ:=
  if L j=some i then (x j-c i)/e else 0

def offRate {n k:ℕ}(w:Fin n→ℝ)(L:Fin n→Option (Fin k))(e:ℝ)(j:Fin n):ℝ:=
  (if L j=none then w j else 0)/e

theorem labelledMass_partition {n k:ℕ}(w:Fin n→ℝ)(L:Fin n→Option (Fin k)):
    (∑ i,labelledMass w L i)+offMass w L=∑ j,w j:=by
  classical
  unfold labelledMass offMass
  rw [sum_comm,←sum_add_distrib]
  apply sum_congr rfl
  intro j _
  cases h:L j with
  | none => simp [h]
  | some i => simp [h,eq_comm]

theorem labelledMass_nonneg {n k:ℕ}(w:Fin n→ℝ)(L:Fin n→Option (Fin k))(i:Fin k)
    (wp:∀ j,0≤w j):0≤labelledMass w L i:=by
  exact sum_nonneg fun j _=>by split_ifs;exact wp j;norm_num

theorem normalWeight_properties {n k:ℕ}(w:Fin n→ℝ)(L:Fin n→Option (Fin k))(i:Fin k)
    (wp:∀ j,0≤w j)(hp:0<labelledMass w L i):
    (∀ j,0≤normalWeight w L i j) ∧ (∑ j,normalWeight w L i j)=1:=by
  constructor
  · intro j
    unfold normalWeight
    exact div_nonneg (by split_ifs;exact wp j;norm_num) hp.le
  · unfold normalWeight
    rw [←sum_div]
    change labelledMass w L i/labelledMass w L i=1
    exact div_self hp.ne'

theorem offRate_properties {n k:ℕ}(w:Fin n→ℝ)(L:Fin n→Option (Fin k))(e:ℝ)(ep:0<e)
    (wp:∀ j,0≤w j):
    (∀ j,0≤offRate w L e j) ∧ (∑ j,offRate w L e j)=offMass w L/e:=by
  constructor
  · intro j
    unfold offRate
    exact div_nonneg (by split_ifs;exact wp j;norm_num) ep.le
  · unfold offRate offMass
    rw [←sum_div]

/-- Every labelled cluster is exactly a normalized shift distribution,
with unnormalised off-cluster rates and no residual term. -/
theorem labelled_stage_decomposition {n k:ℕ}(w x:Fin n→ℝ)(L:Fin n→Option (Fin k))(c:Fin k→ℝ)
    (e t:ℝ)(ep:0<e)(hp:∀ i,0<labelledMass w L i):
    (∑ j,w j*max (x j) t)=
      (∑ i,labelledMass w L i*shiftedFinite (normalWeight w L i) (normalShift x L c e i) (c i) e t)+
        e*(∑ j,offRate w L e j*max (x j) t):=by
  classical
  have B:∀ i,labelledMass w L i*shiftedFinite (normalWeight w L i) (normalShift x L c e i) (c i) e t=
      ∑ j,if L j=some i then w j*max (x j) t else 0:=by
    intro i
    unfold shiftedFinite
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    unfold normalWeight normalShift
    by_cases h:L j=some i
    · simp only [h,if_true]
      have E:c i+e*((x j-c i)/e)=x j:=by field_simp <;> ring
      rw [E]
      field_simp [(hp i).ne']
    · simp [h]
  have C:e*(∑ j,offRate w L e j*max (x j) t)=∑ j,if L j=none then w j*max (x j) t else 0:=by
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    unfold offRate
    by_cases h:L j=none
    · simp only [h,if_true]
      field_simp
    · simp [h]
  simp only [B,C]
  rw [sum_comm,←sum_add_distrib]
  apply sum_congr rfl
  intro j _
  cases h:L j with
  | none=>simp [h]
  | some i=>simp [h,eq_comm]

theorem labelled_single_formula {n:ℕ}(w x:Fin n→ℝ)(L:Fin n→Option (Fin 1))(c e t:ℝ)
    (ep:0<e)(wm:∑ j,w j=1)(hp:0<labelledMass w L 0):
    (∑ j,w j*max (x j) t)=
      (1-e*(∑ j,offRate w L e j))*shiftedFinite (normalWeight w L 0) (normalShift x L (fun _=>c) e 0) c e t+
        e*(∑ j,offRate w L e j*max (x j) t):=by
  have M:=labelledMass_partition w L
  rw [Fin.sum_univ_one,wm] at M
  have O:(∑ j,offRate w L e j)=offMass w L/e:=by unfold offRate offMass;rw [←sum_div]
  have E:labelledMass w L 0=1-e*(∑ j,offRate w L e j):=by
    rw [O]
    field_simp
    nlinarith only [M]
  have H:=labelled_stage_decomposition w x L (fun _=>c) e t ep (fun i=>by fin_cases i;exact hp)
  rw [Fin.sum_univ_one] at H
  rwa [←E]

theorem labelled_double_formula {n:ℕ}(w x:Fin n→ℝ)(L:Fin n→Option (Fin 2))(c0 c1 e t q:ℝ)
    (ep:0<e)(wm:∑ j,w j=1)(hp0:0<labelledMass w L 0)(hp1:0<labelledMass w L 1):
    let c:Fin 2→ℝ:= ![c0,c1]
    let q':ℝ:=labelledMass w L 1/(labelledMass w L 0+labelledMass w L 1)
    (∑ j,w j*max (x j) t)=
      (1-e*(∑ j,offRate w L e j))*((1-q')*shiftedFinite (normalWeight w L 0) (normalShift x L c e 0) c0 e t+
        q'*shiftedFinite (normalWeight w L 1) (normalShift x L c e 1) c1 e t)+
        e*(∑ j,offRate w L e j*max (x j) t):=by
  dsimp only
  let c:Fin 2→ℝ:= ![c0,c1]
  let V:=labelledMass w L 0+labelledMass w L 1
  have Vp:0<V:=add_pos hp0 hp1
  have M:=labelledMass_partition w L
  rw [Fin.sum_univ_two,wm] at M
  have O:(∑ j,offRate w L e j)=offMass w L/e:=by unfold offRate offMass;rw [←sum_div]
  have E:V=1-e*(∑ j,offRate w L e j):=by
    rw [O]
    field_simp
    dsimp [V]
    nlinarith only [M]
  have H:=labelled_stage_decomposition w x L c e t ep (fun i=>by fin_cases i;exact hp0;exact hp1)
  rw [Fin.sum_univ_two] at H
  change _=labelledMass w L 0*shiftedFinite (normalWeight w L 0) (normalShift x L c e 0) c0 e t+
    labelledMass w L 1*shiftedFinite (normalWeight w L 1) (normalShift x L c e 1) c1 e t+_ at H
  rw [H,←E]
  change _=V*((1-labelledMass w L 1/V)*shiftedFinite (normalWeight w L 0) (normalShift x L c e 0) c0 e t+
    (labelledMass w L 1/V)*shiftedFinite (normalWeight w L 1) (normalShift x L c e 1) c1 e t)+_
  have V0:V*(1-labelledMass w L 1/V)=labelledMass w L 0:=by
    field_simp [Vp.ne'];dsimp [V];ring
  have V1:V*(labelledMass w L 1/V)=labelledMass w L 1:=by field_simp [Vp.ne']
  rw [mul_add,←mul_assoc,←mul_assoc,V0,V1]

theorem cluster_rate_bound (m p u v e M:ℝ)(ep:0<e)(M0:0≤M)(p0:0≤p)(p1:p≤1)
    (hm:|m-p|≤M*e)(hu:|u-(1-p)|≤M*e)(hv:m+u=v)(vp:1/2≤v):
    |(m/v-p)/e|≤6*M:=by
  have v0:0<v:=by linarith
  have E:m/v-p=(m-p+p*(1-v))/v:=by field_simp <;> ring
  have V:|1-v|≤2*M*e:=by
    rw [←hv,show 1-(m+u)= -((m-p)+(u-(1-p))) by ring,abs_neg]
    linarith only [abs_add_le (m-p) (u-(1-p)),hm,hu]
  rw [E,abs_div,abs_div,abs_of_pos v0,abs_of_pos ep]
  apply (div_le_iff₀ ep).mpr
  apply (div_le_iff₀ v0).mpr
  have N:|m-p+p*(1-v)|≤3*M*e:=by
    calc
      _≤|m-p|+|p*(1-v)|:=abs_add_le _ _
      _≤3*M*e:=by rw [abs_mul,abs_of_nonneg p0];nlinarith only [hm,mul_le_mul_of_nonneg_left V p0,mul_nonneg (sub_nonneg.mpr p1) (mul_nonneg M0 ep.le)]
  nlinarith only [N,mul_nonneg (mul_nonneg M0 ep.le) (sub_nonneg.mpr vp)]

#print axioms labelledMass_partition
#print axioms normalWeight_properties
#print axioms offRate_properties
#print axioms labelled_stage_decomposition
#print axioms labelled_single_formula
#print axioms labelled_double_formula
#print axioms cluster_rate_bound
end
end OrderValue
