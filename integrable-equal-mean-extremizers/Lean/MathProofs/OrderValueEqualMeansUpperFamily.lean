import MathProofs.OrderValueEqualMeansBoundary

namespace OrderValue
noncomputable section
set_option maxHeartbeats 700000

def emB (c : ℝ) := c/(2+c)
def emAlpha (c : ℝ) := 1+c/2
def emBeta (c : ℝ) := 1+emB c/2
def emQ (c e : ℝ) := 1-c-e
def emSpike (c e : ℝ) := (1-emQ c e*emBeta c)/e

theorem emB_bounds {c : ℝ} (c0 : 3/4≤c) (c1 : c≤4/5) :
    0≤emB c ∧ emB c≤1/3 := by
  have p : 0<2+c := by linarith
  exact ⟨div_nonneg (by linarith) p.le,(div_le_iff₀ p).2 (by linarith)⟩

theorem emB_alpha {c : ℝ} (c0 : 3/4≤c) :
    (1-emB c)*emAlpha c=1 := by
  unfold emB emAlpha
  field_simp [show 2+c≠0 by linarith]

theorem emSpike_ge_two {c e : ℝ} (c0 : 3/4≤c) (c1 : c≤4/5) (ep : 0<e) (e1 : e≤1/100) :
    2≤emSpike c e := by
  have hb := emB_bounds c0 c1
  have hq : emQ c e≤1/4 := by unfold emQ; linarith
  have beta0 : 0≤emBeta c := by unfold emBeta; linarith [hb.1]
  have beta1 : emBeta c≤7/6 := by unfold emBeta; linarith [hb.2]
  have z := mul_le_mul hq beta1 beta0 (by norm_num : (0:ℝ)≤1/4)
  unfold emSpike
  apply (le_div_iff₀ ep).2
  linarith

/-- The rare-spike family for equal means. The disclosed-order advantage
has an explicitly controlled linear correction at positive spike mass. -/
theorem equal_means_upper_family {c ε : ℝ} (c0 : 3/4≤c) (c1 : c≤4/5)
    (ep : 0<ε) (e1 : ε≤1/100) :
    ∃ A : Law 1, ∃ B : Law 2, ∃ C : Law 3,
      mu A=1 ∧ mu B=1 ∧ mu C=1 ∧
      3*hF (stop A) (stop B) (stop C)=3+2*c+(1+c)*emB c/2 ∧
      3*(rF (stop A) (stop B) (stop C)-hF (stop A) (stop B) (stop C))=
        (c*(1-emB c)+emB c*(1-c-ε))/4 := by
  let b := emB c
  let a := emAlpha c
  let d := emBeta c
  let q := emQ c ε
  let s := emSpike c ε
  have b0 : 0≤b := (emB_bounds c0 c1).1
  have b1 : b≤1/3 := (emB_bounds c0 c1).2
  have a0 : 1≤a := by dsimp [a,emAlpha]; linarith
  have d0 : 1≤d := by dsimp [d,emBeta,b]; linarith
  have q0 : 0≤q := by dsimp [q,emQ]; linarith
  have s0 : 2≤s := emSpike_ge_two c0 c1 ep e1
  have ba : (1-b)*a=1 := emB_alpha c0
  have qs : q*d+ε*s=1 := by
    dsimp [s,emSpike,q,d]
    field_simp [ep.ne']
    <;> ring
  let A : Law 1 := ⟨![1],![1],fun i => by fin_cases i <;> norm_num,
    fun i => by fin_cases i <;> norm_num,by norm_num [Fin.sum_univ_succ]⟩
  let B : Law 2 := ⟨![b,1-b],![0,a],fun i => by
      fin_cases i
      · exact b0
      · exact sub_nonneg.mpr (by linarith),
    fun i => by
      fin_cases i
      · exact le_rfl
      · exact (show (0:ℝ)≤1 by norm_num).trans a0,
    by simp [Fin.sum_univ_succ]⟩
  let C : Law 3 := ⟨![c,q,ε],![0,d,s],fun i => by
      fin_cases i
      · exact (show (0:ℝ)≤3/4 by norm_num).trans c0
      · exact q0
      · exact ep.le,
    fun i => by
      fin_cases i
      · exact le_rfl
      · exact (show (0:ℝ)≤1 by norm_num).trans d0
      · exact (show (0:ℝ)≤2 by norm_num).trans s0,
    by simp [Fin.sum_univ_succ,q,emQ]⟩
  have ma : mu A=1 := by norm_num [A,mu,Fin.sum_univ_succ]
  have mb : mu B=1 := by simpa [B,mu,Fin.sum_univ_succ] using ba
  have mc : mu C=1 := by simpa [C,mu,Fin.sum_univ_succ] using qs
  have EA (x : ℝ) (h : 1≤x) : stop A x=x := by simp [A,stop,Fin.sum_univ_succ,max_eq_right h]
  have EB (x : ℝ) (x0 : 0≤x) : stop B x=b*x+(1-b)*max a x := by
    simp [B,stop,Fin.sum_univ_succ,max_eq_right x0]
  have EC (x : ℝ) (x0 : 0≤x) (x2 : x≤2) :
      stop C x=c*x+q*max d x+ε*s := by
    simp [C,stop,Fin.sum_univ_succ,max_eq_right x0,max_eq_left (x2.trans s0),add_assoc]
  have aOne : stop A 1=1 := EA 1 le_rfl
  have bOne : stop B 1=1+b := by rw [EB 1 (by norm_num),max_eq_left a0]; linarith
  have cOne : stop C 1=1+c := by rw [EC 1 (by norm_num) (by norm_num),max_eq_left d0]; linarith
  have bTop : stop B (1+c)=1+c := by
    rw [EB _ (by linarith),max_eq_right (show a≤1+c by dsimp [a,emAlpha]; linarith)]
    ring
  have bMid : stop B a=a := by rw [EB a (by linarith),max_self]; ring
  have cTop : stop C (1+b)=c*(1+b)+q*(1+b)+ε*s := by
    rw [EC _ (by linarith) (by linarith),max_eq_right (show d≤1+b by dsimp [d,emBeta,b] at *; linarith)]
  have cMid : stop C d=1+c*d := by
    rw [EC d (by linarith) (by dsimp [d,emBeta,b] at *; linarith),max_self]
    linarith
  have bmId : ((1+c)+1)/2=a := by dsimp [a,emAlpha]; ring
  have cmId : (1+(1+b))/2=d := by dsimp [d,emBeta,b]; ring
  have aa : 1≤((1+b)+(1+c))/2 := by linarith
  have AA : 1≤1+b := by linarith
  have CC : 1≤1+c := by linarith
  have Fh : 3*hF (stop A) (stop B) (stop C)=3+2*c+(1+c)*b/2 := by
    unfold hF avgF pairF
    rw [stop_zero_eq,stop_zero_eq,stop_zero_eq,ma,mb,mc,aOne,bOne,cOne,
      bmId,cmId,EA _ aa,bMid,cMid]
    dsimp [a,d,emAlpha,emBeta,b]
    ring
  have Fj : 3*(rF (stop A) (stop B) (stop C)-hF (stop A) (stop B) (stop C))=
      (c*(1-b)+b*(1-c-ε))/4 := by
    have R := congrArg (fun x : ℝ => x/3) Fh
    have h : hF (stop A) (stop B) (stop C)=(3+2*c+(1+c)*b/2)/3 := by linarith
    unfold rF
    rw [h]
    unfold pairF
    rw [stop_zero_eq,stop_zero_eq,stop_zero_eq,ma,mb,mc,aOne,bOne,cOne,
      EA _ AA,EA _ CC,bTop,cTop]
    have N : ε*s=1-q*d := by linarith
    rw [N]
    dsimp [d,q,emBeta,emQ,b]
    unfold emB
    field_simp [show 2+c≠0 by linarith]
    <;> ring
  exact ⟨A,B,C,ma,mb,mc,Fh,Fj⟩

#print axioms equal_means_upper_family
end
end OrderValue
