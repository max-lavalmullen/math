import MathProofs.DecisionNoisyFeedbackWheelOperational
import MathProofs.DecisionNoisyFeedbackGraphSymmetry
namespace NoisyWheel
open Finset DecisionNoisyFeedback
noncomputable section
set_option maxHeartbeats 0
abbrev P:=StochasticProtocol (Fin 6) (Fin 2) (Fin 2) (Fin 2)
abbrev T:=Tables (Fin 6) (Fin 2) (Fin 2) (Fin 2)

def endpoint (i:Fin 10) (j:Fin 2):Fin 6:=if j=0 then left i else right i
def incidenceWeight (i:Fin 10) (j:Fin 2):ℝ:=if j=0 then wL i else wR i
def edgeWeight (i:Fin 10) (_j:Fin 2):ℝ:=if i.val<5 then 3 else 4
def wheelFamily:Set (ContextPoint (Fin 6)):= {c | ∃ i:Fin 10,∃ j:Fin 2,c=(H i,endpoint i j)}
def wheelEdge (x z:Fin 6):Prop:=∃ i:Fin 10,x=left i ∧ z=right i

theorem wheel_weights_sum : (∑ i:Fin 10,∑ j:Fin 2,incidenceWeight i j)=320 := by
  norm_num [incidenceWeight,wL,wR,Fin.sum_univ_two,Fin.sum_univ_succ]
theorem edge_weights_sum : (∑ i:Fin 10,∑ j:Fin 2,edgeWeight i j)=70 := by
  norm_num [edgeWeight,Fin.sum_univ_two,Fin.sum_univ_succ]

theorem stoch_linear_upper (w:Fin 10→Fin 2→ℝ) (v:ℝ)
    (B:∀ p:Protocol (Fin 6) (Fin 2) (Fin 2) (Fin 2),
      (∑ i:Fin 10,∑ j:Fin 2,w i j*payoff Q p (H i) (endpoint i j))≤v) (p:P) :
    (∑ i:Fin 10,∑ j:Fin 2,w i j*stochPay Q p (H i) (endpoint i j))≤v := by
  simp_rw [pure_mixture_exact Q p,mul_sum]
  have E : (∑ i:Fin 10,∑ j:Fin 2,∑ t:T,w i j*(protocolWeight p t*payoff Q (tableProtocol t) (H i) (endpoint i j)))=
      ∑ t:T,protocolWeight p t*(∑ i:Fin 10,∑ j:Fin 2,w i j*payoff Q (tableProtocol t) (H i) (endpoint i j)) := by
    simp_rw [mul_sum]
    calc
      _ = ∑ a:Fin 10×Fin 2,∑ t:T,w a.1 a.2*(protocolWeight p t*payoff Q (tableProtocol t) (H a.1) (endpoint a.1 a.2)) := by
        rw [Fintype.sum_prod_type]
      _ = ∑ t:T,∑ a:Fin 10×Fin 2,w a.1 a.2*(protocolWeight p t*payoff Q (tableProtocol t) (H a.1) (endpoint a.1 a.2)) := sum_comm
      _ = _ := by
        apply sum_congr rfl;intro t _
        rw [Fintype.sum_prod_type]
        apply sum_congr rfl;intro i _
        exact sum_congr rfl fun j _=>by ring
  rw [E]
  calc
    _≤∑ t:T,protocolWeight p t*v:=sum_le_sum fun t _=>mul_le_mul_of_nonneg_left (B _) (protocol_weight_nonneg p t)
    _=v:=by rw [←sum_mul,protocol_weight_sum,one_mul]

theorem shared_linear_upper {U:Type} [Fintype U] (p:U→P) (π:U→ℝ)
    (PN:∀ u,0≤π u) (PS:∑ u,π u=1) (w:Fin 10→Fin 2→ℝ) (v:ℝ)
    (B:∀ p:Protocol (Fin 6) (Fin 2) (Fin 2) (Fin 2),(∑ i:Fin 10,∑ j:Fin 2,w i j*payoff Q p (H i) (endpoint i j))≤v) :
    (∑ i:Fin 10,∑ j:Fin 2,w i j*(∑ u,π u*stochPay Q (p u) (H i) (endpoint i j)))≤v := by
  simp_rw [mul_sum]
  have E : (∑ i:Fin 10,∑ j:Fin 2,∑ u,w i j*(π u*stochPay Q (p u) (H i) (endpoint i j)))=
       ∑ u,π u*(∑ i:Fin 10,∑ j:Fin 2,w i j*stochPay Q (p u) (H i) (endpoint i j)) := by
     simp_rw [mul_sum]
     calc
       _ = ∑ a:Fin 10×Fin 2,∑ u,w a.1 a.2*(π u*stochPay Q (p u) (H a.1) (endpoint a.1 a.2)) := by
         rw [Fintype.sum_prod_type]
       _ = ∑ u,∑ a:Fin 10×Fin 2,w a.1 a.2*(π u*stochPay Q (p u) (H a.1) (endpoint a.1 a.2)) := sum_comm
       _ = _ := by
         apply sum_congr rfl;intro u _
         rw [Fintype.sum_prod_type]
         apply sum_congr rfl;intro i _;exact sum_congr rfl fun j _=>by ring
  rw [E]
  calc
    _ ≤ ∑ u,π u*v:=sum_le_sum fun u _=>mul_le_mul_of_nonneg_left (stoch_linear_upper w v B (p u)) (PN u)
    _ = v:=by rw [←sum_mul,PS,one_mul]

theorem wheel_incidence_upper (v:ℝ)
    (HV:SharedFamilyPass (M:=Fin 2) Q wheelFamily v):v≤2903/3200 := by
  rcases HV with ⟨U,I,p,w,WN,WS,HP⟩
  letI:=I
  have J:=shared_linear_upper p w WN WS incidenceWeight (2903/10) (fun t=>by
    simpa [incidenceWeight,endpoint,pureWheelScore,Fin.sum_univ_two] using pure_wheel_upper t)
  have K:(∑ i:Fin 10,∑ j:Fin 2,incidenceWeight i j*v)≤2903/10 :=
    (sum_le_sum fun i _=>sum_le_sum fun j _=>mul_le_mul_of_nonneg_left
      (HP (H i,endpoint i j) ⟨i,j,rfl⟩) (by unfold incidenceWeight;split <;> positivity)).trans J
  simp_rw [←sum_mul] at K
  rw [wheel_weights_sum] at K
  linarith

theorem wheel_edge_upper (v:ℝ) (HV:SharedEdgePass (M:=Fin 2) Q wheelEdge v):v≤91/100 := by
  rcases HV with ⟨U,I,p,w,WN,WS,HP⟩
  letI:=I
  have J:=shared_linear_upper p w WN WS edgeWeight (637/10) (fun t=>by
    simpa [edgeWeight,endpoint,pureBalancedScore,Fin.sum_univ_two,mul_add] using pure_balanced_upper t)
  have K : (∑ i:Fin 10,(if i.val<5 then 3 else 4:ℝ)*(2*v))≤637/10 := by
    apply le_trans _ J
    apply sum_le_sum;intro i _
    have H:=HP (left i) (right i) ⟨i,rfl,rfl⟩
    simp_rw [mul_add,←sum_div,sum_add_distrib] at H
    have H':2*v≤(∑ u,w u*stochPay Q (p u) (NoisyWheel.H i) (left i))+
       ∑ u,w u*stochPay Q (p u) (NoisyWheel.H i) (right i):=by unfold NoisyWheel.H;linarith
    simp [endpoint,edgeWeight,Fin.sum_univ_two]
    rw [←mul_add]
    split_ifs <;> linarith
  have A:(∑ i:Fin 10,(if i.val<5 then 3 else 4:ℝ))=35:=by norm_num [Fin.sum_univ_succ]
  rw [←sum_mul,A] at K;linarith

theorem wheel_incidence_lower : SharedFamilyPass (M:=Fin 2) Q wheelFamily (2903/3200) := by
  let U:=Fin 3×Fin 5×Fin 2
  let p:U→P:=fun u=>pureStochastic (seedProtocol u.1 u.2.1 u.2.2)
  let w:U→ℝ:=fun u=>(seedWeight u.1:ℝ)/640
  refine ⟨U,inferInstance,p,w,fun u=>by dsimp [w];positivity,?_,?_⟩
  · change (∑ u:Fin 3×Fin 5×Fin 2,(seedWeight u.1:ℝ)/640)=1
    simp_rw [Fintype.sum_prod_type,←sum_div]
    have A : (∑ t:Fin 3,∑ _r:Fin 5,∑ _s:Fin 2,(seedWeight t:ℝ))=640:=by exact_mod_cast total_seed
    rw [A];norm_num
  · rintro _ ⟨i,j,rfl⟩
    change 2903/3200≤∑ u:Fin 3×Fin 5×Fin 2,(seedWeight u.1:ℝ)/640*stochPay Q (pureStochastic (seedProtocol u.1 u.2.1 u.2.2)) (H i) (endpoint i j)
    simp_rw [Fintype.sum_prod_type,pureStochastic_pay,endpoint]
    exact (seed_incidence_value i j).ge

theorem wheel_edge_lower : SharedEdgePass (M:=Fin 2) Q wheelEdge (91/100) := by
  let U:=Fin 5×Fin 2
  let p:U→P:=fun u=>pureStochastic (seedProtocol 0 u.1 u.2)
  let w:U→ℝ:=fun _=>1/10
  refine ⟨U,inferInstance,p,w,fun _=>by norm_num [w],?_,?_⟩
  · norm_num [w,U,Fintype.sum_prod_type,Fin.sum_univ_succ]
  · rintro x z ⟨i,rfl,rfl⟩
    change 91/100≤∑ u:Fin 5×Fin 2, (1/10:ℝ)*(stochPay Q (pureStochastic (seedProtocol 0 u.1 u.2)) (H i) (left i)+stochPay Q (pureStochastic (seedProtocol 0 u.1 u.2)) (H i) (right i))/2
    simp_rw [Fintype.sum_prod_type,pureStochastic_pay]
    rw [←seed_balanced_value i]
    apply le_of_eq
    apply sum_congr rfl;intro r _
    apply sum_congr rfl;intro s _
    ring

theorem exact_wheel_incidence (v:ℝ):SharedFamilyPass (M:=Fin 2) Q wheelFamily v↔v≤2903/3200 := by
  refine ⟨wheel_incidence_upper v,?_⟩
  intro h
  rcases wheel_incidence_lower with ⟨U,I,p,w,WN,WS,HP⟩
  exact ⟨U,I,p,w,WN,WS,fun i hi=>h.trans (HP i hi)⟩

theorem exact_wheel_edge (v:ℝ):SharedEdgePass (M:=Fin 2) Q wheelEdge v↔v≤91/100 := by
  refine ⟨wheel_edge_upper v,?_⟩
  intro h
  rcases wheel_edge_lower with ⟨U,I,p,w,WN,WS,HP⟩
  exact ⟨U,I,p,w,WN,WS,fun x z he=>h.trans (HP x z he)⟩

theorem strict_wheel_gap : SharedEdgePass (M:=Fin 2) Q wheelEdge (91/100) ∧ ¬SharedFamilyPass (M:=Fin 2) Q wheelFamily (91/100) :=
  ⟨wheel_edge_lower,fun h=>by have A:=wheel_incidence_upper _ h;norm_num at A⟩

theorem wheel_family_eq : wheelFamily=PairFamily wheelEdge := by
  ext q
  constructor
  · rintro ⟨i,j,rfl⟩
    refine ⟨left i,right i,⟨i,rfl,rfl⟩,rfl,?_⟩
    fin_cases j <;> simp [endpoint]
  · rintro ⟨x,z,⟨i,rfl,rfl⟩,hq,hy⟩
    rcases hy with hy|hy
    · exact ⟨i,0,Prod.ext hq (by simpa [endpoint] using hy)⟩
    · exact ⟨i,1,Prod.ext hq (by simpa [endpoint] using hy)⟩

theorem strict_pair_family_gap :
    SharedEdgePass (M:=Fin 2) Q wheelEdge (91/100) ∧
    ¬SharedFamilyPass (M:=Fin 2) Q (PairFamily wheelEdge) (91/100) := by
  rw [←wheel_family_eq]
  exact strict_wheel_gap

#print axioms wheel_family_eq
#print axioms strict_pair_family_gap

#print axioms wheel_incidence_upper
#print axioms wheel_edge_upper
#print axioms wheel_incidence_lower
#print axioms wheel_edge_lower
#print axioms exact_wheel_incidence
#print axioms exact_wheel_edge
#print axioms strict_wheel_gap
end
end NoisyWheel
