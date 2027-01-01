import MathProofs.DecisionDispatchMomentLP
import MathProofs.DecisionDispatchExactDual
import MathProofs.DecisionDispatchSubsetTilt
namespace DecisionDispatch
open Finset Set
noncomputable section
variable {J:Type} [Fintype J] [DecidableEq J]
def momentRows (A:Finset (Finset J)) (x:J→Bool) (S:{S // S∈A}):ℝ:=walsh S.val x
theorem moment_rows_equiv (A:Finset (Finset J)) (p:(J→Bool)→ℝ):
    p∈finiteMomentSet (momentRows A) (fun _=>0) ↔ WalshClass A p (fun x i=>x i) := by
  constructor
  · rintro ⟨pn,ps,H⟩
    exact ⟨pn,ps,fun S h=>H ⟨S,h⟩⟩
  · rintro ⟨pn,ps,H⟩
    exact ⟨pn,ps,fun S=>H S.val S.property⟩
theorem uniform_facts_feasible (A:Finset (Finset J)) (h:∅∉A):
    WalshClass A uniformFacts (fun x i=>x i) := by
  refine ⟨fun x=>by unfold uniformFacts;positivity,uniform_facts_sum,?_⟩
  intro S hs
  have H:=walsh_uniform_orthogonal S (∅:Finset J)
  have N:S≠∅:=by intro E;subst S;exact h hs
  simpa [walsh,N] using H
/-- Actual favorable decision value has an attainable finite score optimum
and affine moment majorants with arbitrary small dual slack. -/
theorem dispatch_moment_duality (A:Finset (Finset J)) (h:∅∉A) (sing:∀ i,{i}∈A)
    (r d:ℝ) (hn:0<Fintype.card J) (mass:d+(Fintype.card J:ℝ)*r=1):
    ∃ B:ℝ, (∀ p:(J→Bool)→ℝ,WalshClass A p (fun x i=>x i)→∑ x,p x*factScore r d x≤B)∧
      (∃ p:(J→Bool)→ℝ,WalshClass A p (fun x i=>x i)∧
        ∃ (e:J→(J→Bool)→Bool) (dec:J→Bool→Bool),
          dispatchSuccess p (fun _=>1/(Fintype.card J:ℝ)) (symmetricQuery r d) (fun x i=>x i) e dec=(1+B)/2)∧
      (∀ ε:ℝ,0<ε→∃ lam:{S // S∈A}→ℝ,∀ x:J→Bool,
          factScore r d x<B+ε+∑ S,lam S*walsh S.val x) := by
  have ne:(finiteMomentSet (momentRows A) (fun _=>0)).Nonempty:=
    ⟨uniformFacts,(moment_rows_equiv A uniformFacts).mpr (uniform_facts_feasible A h)⟩
  obtain ⟨p,hp,M⟩:=finite_moment_max (momentRows A) (fun _=>0) (factScore r d) ne
  let B:ℝ:=∑ x,p x*factScore r d x
  have upper(q:(J→Bool)→ℝ) (hq:WalshClass A q (fun x i=>x i)):
      ∑ x,q x*factScore r d x≤B:=M q ((moment_rows_equiv A q).mpr hq)
  have hp':WalshClass A p (fun x i=>x i):=(moment_rows_equiv A p).mp hp
  refine ⟨B,upper,?_,?_⟩
  · exact ⟨p,hp',moment_LP_attained A sing p r d hn mass hp'⟩
  · intro ε he
    obtain ⟨lam,H⟩:=finite_moment_linear_majorant (momentRows A) (fun _=>0) (factScore r d) B ε he ne
      (fun q hq=>upper q ((moment_rows_equiv A q).mp hq))
    refine ⟨fun S=> -lam S,?_⟩
    intro x
    have E:∑ S,lam S*((fun _:{S // S∈A}=>0) S-momentRows A x S)=∑ S,-lam S*walsh S.val x:=by
      apply sum_congr rfl;intro S _;unfold momentRows;ring
    rw [←E]
    exact H x
/-- A complete optimality certificate: a feasible known-law maximizing
fact distribution, its deterministic policy, and one exact dual polynomial.
The upper bound holds for every latent label space and all finite shared
and independent local randomization. -/
theorem dispatch_moment_exact_certificate (A:Finset (Finset J)) (h:∅∉A)
    (sing:∀ i,{i}∈A) (r d:ℝ) (hn:0<Fintype.card J)
    (mass:d+(Fintype.card J:ℝ)*r=1):
    ∃ B:ℝ, (∀ p:(J→Bool)→ℝ,WalshClass A p (fun x i=>x i)→∑ x,p x*factScore r d x≤B)∧
      (∃ p:(J→Bool)→ℝ,WalshClass A p (fun x i=>x i)∧
        ∃ (e:J→(J→Bool)→Bool) (dec:J→Bool→Bool),
          dispatchSuccess p (fun _=>1/(Fintype.card J:ℝ)) (symmetricQuery r d) (fun x i=>x i) e dec=(1+B)/2)∧
      (∃ lam:{S // S∈A}→ℝ,∀ x:J→Bool,
          factScore r d x ≤ B+∑ S,lam S*walsh S.val x) := by
  obtain ⟨B,upper,att,_⟩:=dispatch_moment_duality A h sing r d hn mass
  have u:=uniform_facts_feasible A h
  have hp:= (moment_rows_equiv A uniformFacts).mpr u
  have pos:∀ x:J→Bool,0<uniformFacts x := by intro x;unfold uniformFacts;positivity
  obtain ⟨lam,H⟩:=finite_moment_exact_dual (momentRows A) (fun _=>0) (factScore r d) B uniformFacts hp pos
    (fun q hq=>upper q ((moment_rows_equiv A q).mp hq))
  refine ⟨B,upper,att,fun S=> -lam S,?_⟩
  intro x
  have E:∑ S,lam S*((fun _:{S // S∈A}=>0) S-momentRows A x S)=∑ S,-lam S*walsh S.val x:=by
    apply sum_congr rfl;intro S _;unfold momentRows;ring
  rw [←E];exact H x
theorem dispatch_moment_random_upper {Ω U:Type} [Fintype Ω] [DecidableEq Ω] [Fintype U]
    (A:Finset (Finset J)) (sing:∀ i,{i}∈A) (r d B:ℝ) (hn:0<Fintype.card J)
    (mass:d+(Fintype.card J:ℝ)*r=1) (μ:Ω→ℝ) (F:Ω→J→Bool)
    (H:WalshClass A μ F)
    (LP:∀ p:(J→Bool)→ℝ,WalshClass A p (fun x i=>x i)→∑ x,p x*factScore r d x≤B)
    (t:U→KnownRows J Ω) (w:U→ℝ) (wn:∀ u,0≤w u) (ws:∑ u,w u=1):
      (∑ u,w u*knownRandomSuccess μ (fun _=>1/(Fintype.card J:ℝ)) (symmetricQuery r d) F (t u))≤(1+B)/2 := by
  exact known_shared_upper μ _ _ F t w wn ws _ (fun e dec=>moment_LP_upper A sing μ F r d B hn mass H LP e dec)
#print axioms dispatch_moment_exact_certificate
#print axioms dispatch_moment_random_upper
#print axioms moment_rows_equiv
#print axioms uniform_facts_feasible
#print axioms dispatch_moment_duality
end
end DecisionDispatch
