import MathProofs.DecisionNoisyFeedbackWeighted
namespace DecisionNoisyFeedback
open Finset Set
noncomputable section
variable {X B Y M : Type} [Fintype X] [DecidableEq X] [Nonempty X]
  [Fintype B] [DecidableEq B] [Nonempty B] [Fintype Y] [DecidableEq Y]
  [Fintype M] [DecidableEq M] [Nonempty M]

def transportStoch (p:StochasticProtocol X B Y M) (σ:Equiv.Perm X) : StochasticProtocol X B Y M where
  F H b:=p.F (H.image σ) b
  E a z:=p.E (a.1,σ a.2) z
  D a x:=p.D (a.1.image σ,a.2.1,a.2.2) (σ x)
  FN H b:=p.FN _ _
  FS H:=p.FS _
  EN a z:=p.EN _ _
  ES a:=p.ES _
  DN a x:=p.DN _ _
  DS a:= (Equiv.sum_comp σ (p.D (a.1.image σ,a.2.1,a.2.2))).trans (p.DS _)

theorem transport_stoch_pay (Q:B→Y→ℝ) (p:StochasticProtocol X B Y M) (σ:Equiv.Perm X)
    (H:Finset X) (x:X) : stochPay Q (transportStoch p σ) H x=stochPay Q p (H.image σ) (σ x) := rfl

def PairFamily (E:X→X→Prop) : Set (ContextPoint X) :=
  {i | ∃ x z,E x z ∧ i.1={x,z} ∧ (i.2=x ∨ i.2=z)}

def SharedEdgePass (Q:B→Y→ℝ) (E:X→X→Prop) (v:ℝ) : Prop :=
  ∃ (U:Type) (I:Fintype U) (p:U→StochasticProtocol X B Y M) (w:U→ℝ),
    (∀ u,0≤w u) ∧ (@Finset.univ U I).sum w=1 ∧
    ∀ x z,E x z→v≤(@Finset.univ U I).sum
      (fun u=>w u*(stochPay Q (p u) {x,z} x+stochPay Q (p u) {x,z} z)/2)

theorem edge_pass_of_family (Q:B→Y→ℝ) (E:X→X→Prop) (v:ℝ) :
    SharedFamilyPass (M:=M) Q (PairFamily E) v→SharedEdgePass (M:=M) Q E v := by
  rintro ⟨U,I,p,w,WN,WS,HP⟩
  letI:=I
  refine ⟨U,I,p,w,WN,WS,fun x z H=>?_⟩
  have A:=HP ({x,z},x) (show ({x,z},x)∈PairFamily E from ⟨x,z,H,rfl,Or.inl rfl⟩)
  have B:=HP ({x,z},z) (show ({x,z},z)∈PairFamily E from ⟨x,z,H,rfl,Or.inr rfl⟩)
  simp_rw [mul_add,←sum_div,sum_add_distrib]
  linarith

theorem reverse_average (G:Subgroup (Equiv.Perm X)) [Fintype G]
    (f:Finset X→X→ℝ) (x z:X) (τ:G) (hx:(τ:Equiv.Perm X) x=z) (hz:(τ:Equiv.Perm X) z=x) :
    (∑ σ:G,f ({(σ:Equiv.Perm X) x,(σ:Equiv.Perm X) z}) ((σ:Equiv.Perm X) x))=
     ∑ σ:G,f ({(σ:Equiv.Perm X) x,(σ:Equiv.Perm X) z}) ((σ:Equiv.Perm X) z) := by
  rw [←Equiv.sum_comp (Equiv.mulRight τ) (fun σ:G=>f ({(σ:Equiv.Perm X) x,(σ:Equiv.Perm X) z}) ((σ:Equiv.Perm X) x))]
  apply sum_congr rfl;intro σ _
  change f ({(σ:Equiv.Perm X) ((τ:Equiv.Perm X) x),(σ:Equiv.Perm X) ((τ:Equiv.Perm X) z)}) 
     ((σ:Equiv.Perm X) ((τ:Equiv.Perm X) x))=_
  rw [hx,hz,Finset.pair_comm]

theorem reverse_edges_suffice (Q:B→Y→ℝ) (E:X→X→Prop) (v:ℝ)
    (G:Subgroup (Equiv.Perm X)) [Fintype G]
    (pres:∀ (σ:G) x z,E x z→E ((σ:Equiv.Perm X) x) ((σ:Equiv.Perm X) z))
    (rev:∀ x z,E x z→∃ τ:G,(τ:Equiv.Perm X) x=z ∧ (τ:Equiv.Perm X) z=x) :
    SharedEdgePass (M:=M) Q E v↔SharedFamilyPass (M:=M) Q (PairFamily E) v := by
  classical
  refine ⟨?_,edge_pass_of_family Q E v⟩
  rintro ⟨U,I,p,w,WN,WS,HP⟩
  letI:=I
  let n:ℝ:=Fintype.card G
  have np:0<n:=by
    change 0<(Fintype.card G:ℝ)
    exact_mod_cast (Fintype.card_pos : 0<Fintype.card G)
  let p':U×G→StochasticProtocol X B Y M:=fun a=>transportStoch (p a.1) (a.2:Equiv.Perm X)
  let w':U×G→ℝ:=fun a=>w a.1/n
  refine ⟨U×G,inferInstance,p',w',fun a=>div_nonneg (WN a.1) np.le,?_,?_⟩
  · rw [Fintype.sum_prod_type]
    change (∑ u:U,∑ _σ:G,w u/n)=1
    simp only [sum_const,card_univ,nsmul_eq_mul]
    change (∑ u:U,n*(w u/n))=1
    calc
      _ = ∑ u:U,w u := by
        apply sum_congr rfl;intro u _;field_simp
      _ = 1 := WS
  · rintro i ⟨x,z,HE,hH,hy⟩
    obtain ⟨τ,hx,hz⟩:=rev x z HE
    let A:U→G→ℝ:=fun u σ=>stochPay Q (p u) ({(σ:Equiv.Perm X) x,(σ:Equiv.Perm X) z}) ((σ:Equiv.Perm X) x)
    let B':U→G→ℝ:=fun u σ=>stochPay Q (p u) ({(σ:Equiv.Perm X) x,(σ:Equiv.Perm X) z}) ((σ:Equiv.Perm X) z)
    have V (σ:G):v≤∑ u,w u*(A u σ+B' u σ)/2:=HP _ _ (pres σ _ _ HE)
    have L (u:U):(∑ σ:G,A u σ)=∑ σ:G,B' u σ:=reverse_average G (stochPay Q (p u)) x z τ hx hz
    have S := sum_le_sum (s:=univ) (fun σ _=>V σ)
    simp only [sum_const,card_univ,nsmul_eq_mul] at S
    change n*v≤_ at S
    rw [sum_comm] at S
    have S2 : n*v≤∑ u,w u*∑ σ:G,B' u σ := by
      apply S.trans_eq
      apply sum_congr rfl;intro u _
      simp_rw [mul_add,←sum_div,sum_add_distrib,←mul_sum,L]
      ring
    rw [Fintype.sum_prod_type,hH]
    rcases hy with hy|hy
    · rw [hy]
      change v≤∑ u:U,∑ σ:G,(w u/n)*stochPay Q (transportStoch (p u) σ) {x,z} x
      simp only [transport_stoch_pay,Finset.image_insert,Finset.image_singleton]
      change v≤∑ u:U,∑ σ:G,(w u/n)*A u σ
      simp_rw [←mul_sum,L]
      have S3 : (∑ u:U,w u*∑ σ:G,B' u σ)/n≤∑ u:U,(w u/n)*∑ σ:G,B' u σ := by
        rw [sum_div];apply sum_le_sum;intro u _;rw [div_mul_eq_mul_div]
      exact ((le_div_iff₀ np).2 (by linarith)).trans S3
    · rw [hy]
      change v≤∑ u:U,∑ σ:G,(w u/n)*stochPay Q (transportStoch (p u) σ) {x,z} z
      simp only [transport_stoch_pay,Finset.image_insert,Finset.image_singleton]
      change v≤∑ u:U,∑ σ:G,(w u/n)*B' u σ
      simp_rw [←mul_sum]
      have S3 : (∑ u:U,w u*∑ σ:G,B' u σ)/n≤∑ u:U,(w u/n)*∑ σ:G,B' u σ := by
        rw [sum_div];apply sum_le_sum;intro u _;rw [div_mul_eq_mul_div]
      exact ((le_div_iff₀ np).2 (by linarith)).trans S3

#print axioms transport_stoch_pay
#print axioms edge_pass_of_family
#print axioms reverse_average
#print axioms reverse_edges_suffice
end
end DecisionNoisyFeedback
