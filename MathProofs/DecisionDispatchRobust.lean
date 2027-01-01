import MathProofs.DecisionDispatchSymmetrization
namespace DecisionDispatch
open Finset
noncomputable section
variable {J Y M A:Type} [Fintype J] [DecidableEq J] [Fintype Y] [DecidableEq Y]
  [Fintype M] [DecidableEq M] [Nonempty M] [Fintype A] [DecidableEq A] [AddGroup A]
abbrev PureDispatchTables (J Y M A:Type):=(Y→Facts J A→M)×(J→M→A)

def priorValid (p:J→ℝ) (q:J→Facts J A→ℝ):Prop :=
  (∀ i x,0≤q i x) ∧ (∀ i,∑ x,q i x=p i)

def iidValue (Q:J→Y→ℝ) (p:J→ℝ) (t:PureDispatchTables J Y M A):ℝ :=
  ∑ i,p i*iidSiteValue Q t.1 t.2 i

def RobustPurePass (Q:J→Y→ℝ) (p:J→ℝ) (v:ℝ):Prop :=
  ∃ (U:Type) (I:Fintype U) (t:U→PureDispatchTables J Y M A) (w:U→ℝ),
    (∀ u,0≤w u) ∧ (@Finset.univ U I).sum w=1 ∧
    ∀ q,priorValid p q→v≤∑ i,∑ x,q i x*(@Finset.univ U I).sum
      (fun u=>w u*dispatchPay Q (t u).1 (t u).2 i x)

theorem card_facts_pos : 0<(Fintype.card (Facts J A):ℝ) := by
  exact_mod_cast (Fintype.card_pos : 0<Fintype.card (Facts J A))

theorem iid_prior_valid (p:J→ℝ) (pn:∀ i,0≤p i):
    priorValid (A:=A) p (fun i _=>p i/(Fintype.card (Facts J A):ℝ)) := by
  have hp:=card_facts_pos (J:=J) (A:=A)
  refine ⟨fun i _=>div_nonneg (pn i) hp.le,fun i=>?_⟩
  simp only [sum_const,card_univ,nsmul_eq_mul]
  field_simp

theorem robust_lower (Q:J→Y→ℝ) (p:J→ℝ) (t:PureDispatchTables J Y M A):
    RobustPurePass (M:=M) (A:=A) Q p (iidValue Q p t) := by
  classical
  let n:ℝ:=Fintype.card (Facts J A)
  have np:0<n:=card_facts_pos (J:=J) (A:=A)
  let T:Facts J A→PureDispatchTables J Y M A:=fun s=>(shiftEncoder t.1 s,shiftDecoder t.2 s)
  let w:Facts J A→ℝ:=fun _=>1/n
  refine ⟨Facts J A,inferInstance,T,w,fun _=>by dsimp [w];positivity,?_,?_⟩
  · change (∑ _s:Facts J A,(1:ℝ)/n)=1
    simp only [sum_const,card_univ,nsmul_eq_mul]
    change n*(1/n)=1
    field_simp
  · intro q hq
    have E (i:J) (x:Facts J A):
        (∑ s:Facts J A,w s*dispatchPay Q (T s).1 (T s).2 i x)=randomizedPay Q t.1 t.2 i x:=by
      unfold T w randomizedPay
      simp_rw [one_div,mul_comm n⁻¹,←div_eq_mul_inv,←sum_div]
      rfl
    simp_rw [E]
    rw [joint_prior_invariance Q t.1 t.2 q p hq.2]
    exact le_rfl

theorem robust_upper (Q:J→Y→ℝ) (p:J→ℝ) (pn:∀ i,0≤p i) (v:ℝ)
    (HV:RobustPurePass (M:=M) (A:=A) Q p v) :
    ∃ t:PureDispatchTables J Y M A,v≤ iidValue Q p t := by
  classical
  rcases HV with ⟨U,I,t,w,WN,WS,H⟩
  letI:=I
  let n:ℝ:=Fintype.card (Facts J A)
  have np:0<n:=card_facts_pos (J:=J) (A:=A)
  obtain ⟨t',_,ht⟩:=exists_max_image (univ : Finset (PureDispatchTables J Y M A)) (iidValue Q p) univ_nonempty
  refine ⟨t',?_⟩
  have QV:=H (fun i _=>p i/n) (iid_prior_valid (A:=A) p pn)
  have E:(∑ i:J,∑ x:Facts J A,p i/n*(∑ u:U,w u*dispatchPay Q (t u).1 (t u).2 i x))=
      ∑ u:U,w u*iidValue Q p (t u) := by
    simp_rw [mul_sum]
    calc
      _ = ∑ i:J,∑ u:U,∑ x:Facts J A,p i/n*(w u*dispatchPay Q (t u).1 (t u).2 i x) := by
        apply sum_congr rfl;intro i _;rw [sum_comm]
      _ = ∑ u:U,∑ i:J,∑ x:Facts J A,p i/n*(w u*dispatchPay Q (t u).1 (t u).2 i x):=sum_comm
      _ = _ := by
        apply sum_congr rfl;intro u _
        unfold iidValue iidSiteValue
        rw [mul_sum]
        apply sum_congr rfl;intro i _
        rw [sum_div,mul_sum,mul_sum]
        apply sum_congr rfl;intro x _;unfold n;ring
  rw [E] at QV
  calc
    v≤_:=QV
    _≤∑ u:U,w u*iidValue Q p t':=sum_le_sum fun u _=>mul_le_mul_of_nonneg_left (ht (t u) (mem_univ _)) (WN u)
    _=iidValue Q p t':=by rw [←sum_mul,WS,one_mul]

theorem robust_iid_threshold (Q:J→Y→ℝ) (p:J→ℝ) (pn:∀ i,0≤p i) (v:ℝ):
    RobustPurePass (M:=M) (A:=A) Q p v ↔ ∃ t:PureDispatchTables J Y M A,v≤ iidValue Q p t := by
  refine ⟨robust_upper Q p pn v,?_⟩
  rintro ⟨t,ht⟩
  rcases robust_lower Q p t with ⟨U,I,T,w,WN,WS,H⟩
  exact ⟨U,I,T,w,WN,WS,fun q hq=>ht.trans (H q hq)⟩

#print axioms robust_iid_threshold
end
end DecisionDispatch
