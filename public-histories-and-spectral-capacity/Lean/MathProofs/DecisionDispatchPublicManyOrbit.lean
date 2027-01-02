import MathProofs.DecisionDispatchPublicManyPrior
import MathProofs.DecisionDispatchPublicManyAssembly
namespace DecisionDispatch
open Finset
noncomputable section
variable {P Ω:Type} [Fintype P] [DecidableEq P] [Fintype Ω]
theorem public_many_orbit_joint (p:ℝ) (hp:0<p) (hp1:p<1) (n k:ℕ) (hn:0<n)
    (μ:(P→Bool)→Ω→ℝ) (F:(P→Bool)→Ω→Fin n→Bool)
    (power:∀ (S:Finset P) (y:P→Bool) (j:ℕ),S.card+j≤k→
      (∑ z:P→Bool,publicManyProb p z*marginalMatch S z y*
        (∑ i,μ z i*(centeredSum p (F z i)/Real.sqrt (n:ℝ))^j))=
        (∏ i∈S,bernProb p (y i))*publicBitIIDMoment p j n):
    biasedMarginal p (publicManyMass p (fun z=>biasedOrbitMass (J:=Fin n) (μ z)))
      (publicManyFact (fun z=>biasedOrbitFact (F z))) k:=by
  apply (public_many_marginal_iff p k _ _).mpr
  intro S T h y a
  let c:ℝ:=∏ i∈S,bernProb p (y i)
  have cp:0<c:=by
    unfold c;apply prod_pos;intro i _;cases y i <;> simp [bernProb,hp,sub_pos.mpr hp1]
  let ν(v:(P→Bool)×Ω):ℝ:=publicManyProb p v.1*marginalMatch S v.1 y*μ v.1 v.2/c
  let G(v:(P→Bool)×Ω):Fin n→Bool:=F v.1 v.2
  have H(j:ℕ)(hj:j≤T.card):
      (∑ v,ν v*(centeredSum p (G v)/Real.sqrt (n:ℝ))^j)=publicBitIIDMoment p j n:=by
    have Q:=power S y j (by omega)
    calc
      _=(∑ z:P→Bool,publicManyProb p z*marginalMatch S z y*
          (∑ i,μ z i*(centeredSum p (F z i)/Real.sqrt (n:ℝ))^j))/c:=by
        rw [Fintype.sum_prod_type,sum_div]
        apply sum_congr rfl;intro z _;rw [mul_sum,sum_div]
        apply sum_congr rfl;intro i _;unfold ν G;ring
      _=_:=by rw [Q];change c*publicBitIIDMoment p j n/c=_;field_simp [cp.ne']
  have V:=(biased_orbit_marginal_of_power_match p n T.card ν G
    (biased_unnormalize_moments p n _ hn ν G H)).2 T le_rfl a
  have E:(∑ z:P→Bool,publicManyProb p z*marginalMatch S z y*
          (∑ i,biasedOrbitMass (J:=Fin n) (μ z) i*marginalMatch T (biasedOrbitFact (F z) i) a))=
      c*(∑ v:((P→Bool)×Ω)×Equiv.Perm (Fin n),biasedOrbitMass ν v*marginalMatch T (biasedOrbitFact G v) a):=by
    rw [Fintype.sum_prod_type,mul_sum]
    simp_rw [Fintype.sum_prod_type,mul_sum]
    apply sum_congr rfl;intro z _
    apply sum_congr rfl;intro i _
    apply sum_congr rfl;intro σ _
    unfold biasedOrbitMass ν
    change _ = c*(publicManyProb p z*marginalMatch S z y*μ z i/c / ((Fintype.card (Equiv.Perm (Fin n))):ℝ) * _)
    have Q:biasedOrbitFact G ((z,i),σ)=biasedOrbitFact (F z) (i,σ):=rfl
    rw [Q]
    field_simp [cp.ne'];ring
  rw [E,V]
#print axioms public_many_orbit_joint
end
end DecisionDispatch
