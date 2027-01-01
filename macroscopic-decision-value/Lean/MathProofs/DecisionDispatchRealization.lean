import MathProofs.DecisionDispatchBinaryFormula
import MathProofs.DecisionDispatchExchangeable
namespace DecisionDispatch
open Finset
noncomputable section
variable {J Ω:Type} [Fintype J] [DecidableEq J] [Fintype Ω]
theorem ordered_pair_permutation (a b c d:J) (hab:a≠b) (hcd:c≠d) :
    ∃ τ:Equiv.Perm J,τ a=c∧τ b=d := by
  let p:=Equiv.swap a c
  have A:p a=c:=Equiv.swap_apply_left a c
  have B:p b≠c:=by intro h;exact hab (p.injective (A.trans h.symm))
  let q:=Equiv.swap (p b) d
  have C:q c=c:=Equiv.swap_apply_of_ne_of_ne B.symm hcd
  have D:q (p b)=d:=Equiv.swap_apply_left (p b) d
  exact ⟨q*p,by change q (p a)=c;rw [A,C],D⟩
def orbitFact (F:Ω→J→Bool) (w:Ω×(Equiv.Perm J)×Bool) (i:J):Bool :=
  if w.2.2 then F w.1 (w.2.1 i) else !(F w.1 (w.2.1 i))
def orbitMass (μ:Ω→ℝ) (w:Ω×(Equiv.Perm J)×Bool):ℝ :=
  μ w.1/(2*(Fintype.card (Equiv.Perm J):ℝ))
theorem orbit_mass_sum (μ:Ω→ℝ) (hs:∑ ω,μ ω=1) :
    (∑ w:Ω×(Equiv.Perm J)×Bool,orbitMass (J:=J) μ w)=1 := by
  have P:0<(Fintype.card (Equiv.Perm J):ℝ):=by exact_mod_cast Fintype.card_pos (α:=Equiv.Perm J)
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type,orbitMass,Fintype.sum_bool]
  have H (ω:Ω): (∑ _τ:Equiv.Perm J,(μ ω/(2*(Fintype.card (Equiv.Perm J):ℝ))+μ ω/(2*(Fintype.card (Equiv.Perm J):ℝ))))=μ ω := by
    rw [sum_const,card_univ,nsmul_eq_mul];field_simp <;> ring
  simp_rw [H];exact hs
theorem orbit_sign_fair (μ:Ω→ℝ) (F:Ω→J→Bool) (i:J):
    (∑ w:Ω×(Equiv.Perm J)×Bool,orbitMass (J:=J) μ w*bitSign (orbitFact F w i))=0 := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type,orbitFact,orbitMass,Fintype.sum_bool]
  apply sum_eq_zero;intro ω _
  apply sum_eq_zero;intro τ _
  cases F ω (τ i) <;> norm_num [bitSign] <;> ring
theorem orbit_second_preserved (μ:Ω→ℝ) (F:Ω→J→Bool) :
    (∑ w:Ω×(Equiv.Perm J)×Bool,orbitMass (J:=J) μ w*(∑ i,bitSign (orbitFact F w i))^2)
     =∑ ω,μ ω*(∑ i,bitSign (F ω i))^2 := by
  have H (ω:Ω) (τ:Equiv.Perm J) (b:Bool):
      (∑ i,bitSign (orbitFact F (ω,τ,b) i))^2=(∑ i,bitSign (F ω i))^2 := by
    cases b
    · have E:(∑ i,bitSign (orbitFact F (ω,τ,false) i))= -(∑ i,bitSign (F ω i)):=by
        rw [←sum_neg_distrib,←Equiv.sum_comp τ (fun i=> -bitSign (F ω i))]
        apply sum_congr rfl;intro i _
        cases h : F ω (τ i) <;> norm_num [orbitFact,bitSign,h]
      rw [E,neg_sq]
    · change (∑ i,bitSign (F ω (τ i)))^2=_
      rw [Equiv.sum_comp τ (fun i=>bitSign (F ω i))]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type,H,orbitMass,Fintype.sum_bool]
  apply sum_congr rfl;intro ω _
  rw [sum_const,card_univ,nsmul_eq_mul]
  have P:0<(Fintype.card (Equiv.Perm J):ℝ):=by exact_mod_cast Fintype.card_pos (α:=Equiv.Perm J)
  field_simp <;> ring
theorem orbit_pair_invariant (μ:Ω→ℝ) (F:Ω→J→Bool) (i j k l:J) (hij:i≠j) (hkl:k≠l):
    (∑ w:Ω×(Equiv.Perm J)×Bool,orbitMass (J:=J) μ w*bitSign (orbitFact F w i)*bitSign (orbitFact F w j))
    =∑ w:Ω×(Equiv.Perm J)×Bool,orbitMass (J:=J) μ w*bitSign (orbitFact F w k)*bitSign (orbitFact F w l) := by
  obtain ⟨τ,A,B⟩:=ordered_pair_permutation i j k l hij hkl
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  apply sum_congr rfl;intro ω _
  simp only [Fintype.sum_prod_type]
  rw [←Equiv.sum_comp (Equiv.mulRight τ) (fun σ:Equiv.Perm J=>∑ b:Bool,
      orbitMass (J:=J) μ (ω,σ,b)*bitSign (orbitFact F (ω,σ,b) i)*bitSign (orbitFact F (ω,σ,b) j))]
  apply sum_congr rfl;intro σ _
  apply sum_congr rfl;intro b _
  change _ = _
  simp [orbitMass,orbitFact,Equiv.Perm.mul_apply,A,B]
/-- Symmetrize any finite base law by a uniform permutation and independent
global sign. If its total-sign square has mean n, it becomes pairwise fair. -/
theorem realize_pairwise_law (μ:Ω→ℝ) (F:Ω→J→Bool)
    (μn:∀ ω,0≤μ ω) (μs:∑ ω,μ ω=1) (hn:1<Fintype.card J)
    (moment:∑ ω,μ ω*(∑ i,bitSign (F ω i))^2=(Fintype.card J:ℝ)):
    (∀ w:Ω×(Equiv.Perm J)×Bool,0≤orbitMass (J:=J) μ w) ∧
    (∑ w:Ω×(Equiv.Perm J)×Bool,orbitMass (J:=J) μ w)=1 ∧
    (∀ i,∑ w:Ω×(Equiv.Perm J)×Bool,orbitMass (J:=J) μ w*bitSign (orbitFact F w i)=0) ∧
    (∀ i j,(∑ w:Ω×(Equiv.Perm J)×Bool,orbitMass (J:=J) μ w*bitSign (orbitFact F w i)*bitSign (orbitFact F w j))=if i=j then 1 else 0) := by
  have P:0<(Fintype.card (Equiv.Perm J):ℝ):=by exact_mod_cast Fintype.card_pos (α:=Equiv.Perm J)
  refine ⟨fun w=>div_nonneg (μn w.1) (by positivity),orbit_mass_sum μ μs,orbit_sign_fair μ F,?_⟩
  have existsPair:∃ i j:J,i≠j:=by
    haveI : Nontrivial J := Fintype.one_lt_card_iff_nontrivial.mp hn
    exact exists_pair_ne J
  obtain ⟨a,b,hab⟩:=existsPair
  let X:Ω×(Equiv.Perm J)×Bool→J→ℝ:=fun w i=>bitSign (orbitFact F w i)
  let c:=∑ w:Ω×(Equiv.Perm J)×Bool,orbitMass (J:=J) μ w*X w a*X w b
  have Hd (w:Ω×(Equiv.Perm J)×Bool) (i:J): (X w i)^2=1:=by
    unfold X;cases h:orbitFact F w i <;> norm_num [bitSign,h]
  have Hc (i j:J) (h:i≠j):
      (∑ w,orbitMass μ w*X w i*X w j)=c:=orbit_pair_invariant μ F i j a b h hab
  have Hm:(∑ w,orbitMass μ w*(∑ i,X w i)^2)=(Fintype.card J:ℝ):=by
    unfold X;rw [orbit_second_preserved μ F,moment]
  exact exchangeable_pair_moment (orbitMass μ) X c (orbit_mass_sum μ μs) Hd Hc hn Hm
#print axioms ordered_pair_permutation
#print axioms orbit_mass_sum
#print axioms orbit_sign_fair
#print axioms orbit_second_preserved
#print axioms orbit_pair_invariant
#print axioms realize_pairwise_law
end
end DecisionDispatch
