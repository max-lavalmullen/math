import MathProofs.OrderValueMomentHorizon
namespace OrderValue
open MeasureTheory Filter Topology Finset Set
noncomputable section
set_option maxHeartbeats 1500000

abbrev HorizonMomentVec (n k:ℕ):=Fin n→Fin k→ℝ
abbrev HorizonMomentData (n k:ℕ):=HorizonMomentVec n k×HorizonMomentVec n k×HorizonMomentVec n k

def momMass {n k:ℕ} (D:HorizonMomentData n k) (i:Fin n):ℝ:=∑ j,D.1 i j
def momMean {n k:ℕ} (D:HorizonMomentData n k) (i:Fin n):ℝ:=∑ j,D.2.1 i j
def momBudget {n k:ℕ} (D:HorizonMomentData n k) (i:Fin n):ℝ:=∑ j,D.2.2 i j
def momStage {n k:ℕ} (D:HorizonMomentData n k) (i:Fin n) (t:ℝ):ℝ:=∑ j,max (D.2.1 i j) (D.1 i j*t)
def momBox {n k:ℕ} (m V:Fin n→ℝ):Set (HorizonMomentData n k):=
  (Set.univ.pi fun _:Fin n=>Set.univ.pi fun _:Fin k=>Icc (0:ℝ) 1) ×ˢ
  (Set.univ.pi fun i:Fin n=>Set.univ.pi fun _:Fin k=>Icc (0:ℝ) (m i)) ×ˢ
  (Set.univ.pi fun i:Fin n=>Set.univ.pi fun _:Fin k=>Icc (0:ℝ) (V i))

theorem momMass_cont {n k:ℕ} (i:Fin n):Continuous (fun D:HorizonMomentData n k=>momMass D i):=by
  unfold momMass
  apply continuous_finset_sum
  intro j hj
  fun_prop
theorem momMean_cont {n k:ℕ} (i:Fin n):Continuous (fun D:HorizonMomentData n k=>momMean D i):=by
  unfold momMean
  apply continuous_finset_sum
  intro j hj
  fun_prop
theorem momBudget_cont {n k:ℕ} (i:Fin n):Continuous (fun D:HorizonMomentData n k=>momBudget D i):=by
  unfold momBudget
  apply continuous_finset_sum
  intro j hj
  fun_prop

def powerConstraints {n k:ℕ} (m V:Fin n→ℝ) (q:ℝ):Set (HorizonMomentData n k) :=
  ⋂ i:Fin n, {D | momMass D i=1} ∩ {D | momMean D i=m i} ∩ {D | momBudget D i≤V i} ∩
    (⋂ j:Fin k,{D | (D.2.1 i j)^(q+1)≤(D.1 i j)^q*D.2.2 i j})
def powerAdmissible {n k:ℕ} (m V:Fin n→ℝ) (q:ℝ):Set (HorizonMomentData n k):=momBox m V∩powerConstraints m V q

theorem powerAdmissible_compact {n k:ℕ} (m V:Fin n→ℝ) (q:ℝ) (hq:0<q):IsCompact (powerAdmissible (k:=k) m V q):=by
  have K:IsCompact (momBox (k:=k) m V):=by
    unfold momBox
    exact (isCompact_univ_pi (fun _=>isCompact_univ_pi fun _=>isCompact_Icc)).prod
      ((isCompact_univ_pi (fun _=>isCompact_univ_pi fun _=>isCompact_Icc)).prod
        (isCompact_univ_pi (fun _=>isCompact_univ_pi fun _=>isCompact_Icc)))
  have C:IsClosed (powerConstraints (k:=k) m V q):=by
    unfold powerConstraints
    apply isClosed_iInter
    intro i
    refine (((isClosed_eq (momMass_cont (k:=k) i) continuous_const).inter (isClosed_eq (momMean_cont (k:=k) i) continuous_const)).inter
        (isClosed_le (momBudget_cont (k:=k) i) continuous_const)).inter ?_
    apply isClosed_iInter
    intro j
    apply isClosed_le
    · exact (Real.continuous_rpow_const (by linarith:0≤q+1)).comp (by fun_prop)
    · exact ((Real.continuous_rpow_const hq.le).comp (by fun_prop)).mul (by fun_prop)
  exact K.inter_right C

theorem powerLaw_admissible {n k:ℕ} (m V:Fin n→ℝ) (q:ℝ) (hq:0<q) (W:Fin n→Law k) (hm:∀ i,mu (W i)=m i) (hV:∀ i,panelPowerMoment (W i) (q+1)≤V i):
    ((fun i=>(W i).p,fun i j=>(W i).p j*(W i).x j,fun i j=>(W i).p j*(W i).x j^(q+1)):HorizonMomentData n k)∈powerAdmissible m V q:=by
  refine ⟨?_,?_⟩
  · unfold momBox
    refine ⟨?_,?_,?_⟩
    · intro i hi j hj
      refine ⟨(W i).pp j,?_⟩
      have H: (W i).p j≤∑ l,(W i).p l:=single_le_sum (fun l _=>(W i).pp l) (mem_univ j)
      rwa [(W i).mass] at H
    · intro i hi j hj
      refine ⟨mul_nonneg ((W i).pp j) ((W i).xp j),?_⟩
      have H:(W i).p j*(W i).x j≤mu (W i):=single_le_sum (fun l _=>mul_nonneg ((W i).pp l) ((W i).xp l)) (mem_univ j)
      rwa [hm i] at H
    · intro i hi j hj
      refine ⟨mul_nonneg ((W i).pp j) (Real.rpow_nonneg ((W i).xp _) _),?_⟩
      exact (single_le_sum (fun l _=>mul_nonneg ((W i).pp l) (Real.rpow_nonneg ((W i).xp l) (q+1))) (mem_univ j)).trans (hV i)
  · apply mem_iInter.mpr
    intro i
    refine ⟨⟨⟨(W i).mass,hm i⟩,hV i⟩,?_⟩
    apply mem_iInter.mpr
    intro j
    change ((W i).p j*(W i).x j)^(q+1)≤((W i).p j)^q*((W i).p j*(W i).x j^(q+1))
    rw [Real.mul_rpow ((W i).pp j) ((W i).xp j),Real.rpow_add_of_nonneg ((W i).pp j) hq.le (by norm_num:0≤(1:ℝ)),Real.rpow_one]
    ring_nf
    exact le_rfl

theorem powerCoord {n k:ℕ} (m V:Fin n→ℝ) (q:ℝ) (hq:0<q) (D:HorizonMomentData n k) (h:D∈powerAdmissible m V q) (i:Fin n) (j:Fin k):
    0≤D.1 i j ∧ 0≤D.2.1 i j ∧ 0≤D.2.2 i j ∧ (D.2.1 i j)^(q+1)≤(D.1 i j)^q*D.2.2 i j:=
  ⟨(h.1.1 i (mem_univ i) j (mem_univ j)).1,(h.1.2.1 i (mem_univ i) j (mem_univ j)).1,
    (h.1.2.2 i (mem_univ i) j (mem_univ j)).1,mem_iInter.mp (mem_iInter.mp h.2 i).2 j⟩

theorem powerSums {n k:ℕ} (m V:Fin n→ℝ) (q:ℝ) (hq:0<q) (D:HorizonMomentData n k) (h:D∈powerAdmissible m V q) (i:Fin n):
    momMass D i=1 ∧ momMean D i=m i ∧ momBudget D i≤V i:=by
  have H:=mem_iInter.mp h.2 i
  exact ⟨H.1.1.1,H.1.1.2,H.1.2⟩

def powerLaw {n k:ℕ} (m V:Fin n→ℝ) (q:ℝ) (hq:0<q) (D:HorizonMomentData n k) (h:D∈powerAdmissible m V q) (i:Fin n):Law k where
  p:=D.1 i
  x:=fun j=>D.2.1 i j/D.1 i j
  pp:=fun j=>(powerCoord m V q hq D h i j).1
  xp:=fun j=>div_nonneg (powerCoord m V q hq D h i j).2.1 (powerCoord m V q hq D h i j).1
  mass:=(powerSums m V q hq D h i).1

theorem powerLaw_weighted_atom {n k:ℕ} (m V:Fin n→ℝ) (q:ℝ) (hq:0<q) (D:HorizonMomentData n k) (h:D∈powerAdmissible m V q) (i:Fin n) (j:Fin k):
    D.1 i j*(powerLaw m V q hq D h i).x j=D.2.1 i j:=by
  obtain ⟨hp,hm,hs,H⟩:=powerCoord m V q hq D h i j
  change D.1 i j*(D.2.1 i j/D.1 i j)=D.2.1 i j
  by_cases P:D.1 i j=0
  · rw [P,zero_mul]
    rw [P,Real.zero_rpow hq.ne',zero_mul] at H
    have H0:0<(q+1):=by linarith
    have E:= (Real.rpow_le_rpow_iff (by exact hm) (by norm_num:0≤(0:ℝ)) H0).1 (by simpa only [Real.zero_rpow H0.ne'] using H)
    linarith
  · field_simp [P]

theorem powerLaw_mean {n k:ℕ} (m V:Fin n→ℝ) (q:ℝ) (hq:0<q) (D:HorizonMomentData n k) (h:D∈powerAdmissible m V q) (i:Fin n):
    mu (powerLaw m V q hq D h i)=m i:=by
  unfold mu
  change (∑ j,D.1 i j*(powerLaw m V q hq D h i).x j)=m i
  simp only [powerLaw_weighted_atom]
  exact (powerSums m V q hq D h i).2.1

theorem powerLaw_budget {n k:ℕ} (m V:Fin n→ℝ) (q:ℝ) (hq:0<q) (D:HorizonMomentData n k) (h:D∈powerAdmissible m V q) (i:Fin n):
    panelPowerMoment (powerLaw m V q hq D h i) (q+1)≤V i:=by
  apply le_trans _ (powerSums m V q hq D h i).2.2
  unfold panelPowerMoment momBudget
  apply sum_le_sum
  intro j hj
  obtain ⟨hp,hm,hs,H⟩:=powerCoord m V q hq D h i j
  change D.1 i j*(D.2.1 i j/D.1 i j)^(q+1)≤D.2.2 i j
  by_cases P:D.1 i j=0
  · simpa [P] using hs
  · have P0:0<D.1 i j:=lt_of_le_of_ne hp (Ne.symm P)
    rw [Real.div_rpow hm hp,Real.rpow_add P0,Real.rpow_one,show D.1 i j*(D.2.1 i j^(q+1)/((D.1 i j)^q*D.1 i j))=D.2.1 i j^(q+1)/(D.1 i j)^q by field_simp [P,(Real.rpow_pos_of_pos P0 q).ne'] <;> ring]
    exact (div_le_iff₀ (Real.rpow_pos_of_pos P0 q)).2 (by simpa only [mul_comm] using H)

theorem powerLaw_stage {n k:ℕ} (m V:Fin n→ℝ) (q:ℝ) (hq:0<q) (D:HorizonMomentData n k) (h:D∈powerAdmissible m V q) (i:Fin n) (t:ℝ):
    stop (powerLaw m V q hq D h i) t=momStage D i t:=by
  unfold momStage stop
  apply sum_congr rfl
  intro j hj
  change D.1 i j*max ((powerLaw m V q hq D h i).x j) t=max (D.2.1 i j) (D.1 i j*t)
  rw [mul_max_of_nonneg _ _ (powerCoord m V q hq D h i j).1,powerLaw_weighted_atom]


#print axioms powerAdmissible_compact
#print axioms powerLaw_admissible
#print axioms powerLaw_stage
#print axioms powerLaw_mean
#print axioms powerLaw_budget
end
end OrderValue
