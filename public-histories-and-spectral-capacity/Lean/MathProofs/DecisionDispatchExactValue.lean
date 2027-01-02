import MathProofs.DecisionDispatchRealization
import MathProofs.DecisionDispatchHullExact
import MathProofs.DecisionDispatchIntegrated
namespace DecisionDispatch
open Finset
noncomputable section
variable {J Ω:Type} [Fintype J] [DecidableEq J] [Fintype Ω]
def factMagnitude (x:J→Bool):ℝ:=|∑ i,bitSign (x i)|
def factSquare (x:J→Bool):ℝ:=factMagnitude x^2
def factScore (r d:ℝ) (x:J→Bool):ℝ:=sliceScore (Fintype.card J:ℝ) r d (factMagnitude x)
def signFacts (s:J→ℝ) (F:Ω→J→Bool) (ω:Ω) (i:J):Bool :=
    if s i=1 then F ω i else !(F ω i)
theorem sign_facts_value (s:J→ℝ) (hs:∀ i,s i=1∨s i= -1) (F:Ω→J→Bool) (ω:Ω) (i:J):
    bitSign (signFacts s F ω i)=s i*bitSign (F ω i) := by
  rcases hs i with h|h <;> cases hf:F ω i <;> norm_num [h,hf,signFacts,bitSign]
theorem signed_magnitude_formula (s:J→ℝ) (hs:∀ i,s i=1∨s i= -1) (F:Ω→J→Bool) (ω:Ω):
    factMagnitude (signFacts s F ω)=|∑ i,s i*bitSign (F ω i)| := by
  unfold factMagnitude;simp_rw [sign_facts_value s hs F ω]
theorem orbit_magnitude_preserved (F:Ω→J→Bool) (ω:Ω) (τ:Equiv.Perm J) (b:Bool):
    factMagnitude (orbitFact F (ω,τ,b))=factMagnitude (F ω) := by
  unfold factMagnitude
  cases b
  · have E:(∑ i,bitSign (orbitFact F (ω,τ,false) i))= -(∑ i,bitSign (F ω i)):=by
      rw [←sum_neg_distrib,←Equiv.sum_comp τ (fun i=> -bitSign (F ω i))]
      apply sum_congr rfl;intro i _
      cases h : F ω (τ i) <;> norm_num [orbitFact,bitSign,h]
    rw [E,abs_neg]
  · change |∑ i,bitSign (F ω (τ i))|=_
    rw [Equiv.sum_comp τ (fun i=>bitSign (F ω i))]
theorem orbit_score_preserved (μ:Ω→ℝ) (F:Ω→J→Bool) (r d:ℝ):
    (∑ w:Ω×(Equiv.Perm J)×Bool,orbitMass (J:=J) μ w*factScore r d (orbitFact F w))
      =∑ ω,μ ω*factScore r d (F ω) := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type,factScore,orbit_magnitude_preserved,orbitMass,Fintype.sum_bool]
  apply sum_congr rfl;intro ω _
  rw [sum_const,card_univ,nsmul_eq_mul]
  have P:0<(Fintype.card (Equiv.Perm J):ℝ):=by exact_mod_cast Fintype.card_pos (α:=Equiv.Perm J)
  field_simp <;> ring
/-- Every admissible chord of the finite sign-magnitude table is achieved by a
fair pairwise-independent law and a deterministic encoder/decoder. -/
theorem attain_fact_chord (r d:ℝ) (hn:1<Fintype.card J)
    (mass:d+(Fintype.card J:ℝ)*r=1)
    (z:(J→Bool)×(J→Bool))
    (hz:admissiblePair factSquare (Fintype.card J:ℝ) z):
    ∃ (μ:Bool×(Equiv.Perm J)×Bool→ℝ) (F:Bool×(Equiv.Perm J)×Bool→J→Bool),
      (∀ ω,0≤μ ω) ∧ (∑ ω,μ ω=1) ∧
      (∀ i,∑ ω,μ ω*bitSign (F ω i)=0) ∧
      (∀ i j,(∑ ω,μ ω*bitSign (F ω i)*bitSign (F ω j))=if i=j then 1 else 0) ∧
      ∃ e dec, dispatchSuccess μ (fun _=>1/(Fintype.card J:ℝ)) (symmetricQuery r d) F e dec =
        (1+chordScore factSquare (factScore r d) (Fintype.card J:ℝ) z)/2 := by
  obtain ⟨w,wn,w1,W,V⟩:=chord_two_weights factSquare (factScore r d) (Fintype.card J:ℝ) z hz
  let μ:Bool→ℝ:=fun b=>if b then w else 1-w
  let F:Bool→J→Bool:=fun b=>if b then z.2 else z.1
  have μn:∀ b,0≤μ b:=by intro b;cases b <;> simp [μ] <;> linarith
  have μs:(∑ b,μ b)=1:=by simp [Fintype.sum_bool,μ]
  have moment:(∑ b,μ b*(∑ i,bitSign (F b i))^2)=(Fintype.card J:ℝ):=by
    simp only [Fintype.sum_bool,μ,F,if_true,if_false,Bool.false_eq_true]
    unfold factSquare factMagnitude at W
    simp only [sq_abs] at W
    linarith
  obtain ⟨Mnon,Ms,Ffair,Fpair⟩:=realize_pairwise_law μ F μn μs hn moment
  let s:J→ℝ:=fun _=>1
  have hs:∀ i,s i=1∨s i= -1:=fun _=>Or.inl rfl
  have hp:0<Fintype.card J:=by omega
  refine ⟨orbitMass μ,orbitFact F,Mnon,Ms,Ffair,Fpair,
      bestEncoder (fun _=>1/(Fintype.card J:ℝ)) (symmetricQuery r d) (orbitFact F) s,signDecoder s,?_⟩
  rw [dispatch_success_corr _ _ _ _ _ _ Ms (uniform_query_normalized hp) (symmetric_query_normalized r d mass),
      sign_formula_attained _ _ _ _ s hs Ffair,symmetric_envelope_slice _ _ s hs r d hp]
  simp only [s,one_mul]
  change (1+(∑ w,orbitMass μ w*factScore r d (orbitFact F w)))/2=_
  rw [orbit_score_preserved μ F r d]
  simp only [Fintype.sum_bool,μ,F,if_true,if_false,Bool.false_eq_true]
  linarith
/-- Any policy on any pairwise-independent fair fact law is bounded by the
maximum admissible chord of the same finite table. -/
theorem bound_fact_chord (μ:Ω→ℝ) (F:Ω→J→Bool) (r d B:ℝ)
    (hn:0<Fintype.card J) (mass:d+(Fintype.card J:ℝ)*r=1)
    (μn:∀ ω,0≤μ ω) (μs:∑ ω,μ ω=1)
    (fair:∀ i,∑ ω,μ ω*bitSign (F ω i)=0)
    (hc:∀ i j,(∑ ω,μ ω*bitSign (F ω i)*bitSign (F ω j))=if i=j then 1 else 0)
    (upper:∀ z:(J→Bool)×(J→Bool),admissiblePair factSquare (Fintype.card J:ℝ) z→
      chordScore factSquare (factScore r d) (Fintype.card J:ℝ) z≤B)
    (e:J→Ω→Bool) (dec:J→Bool→Bool):
    dispatchSuccess μ (fun _=>1/(Fintype.card J:ℝ)) (symmetricQuery r d) F e dec≤(1+B)/2 := by
  obtain ⟨s,hs,H⟩:=pure_formula_dominance μ (fun _=>1/(Fintype.card J:ℝ)) (symmetricQuery r d) F e dec μn fair
  rw [symmetric_envelope_slice μ F s hs r d hn] at H
  have M:(∑ ω,μ ω*factSquare (signFacts s F ω))=(Fintype.card J:ℝ):=by
    unfold factSquare
    simp_rw [signed_magnitude_formula s hs F]
    exact signed_second μ F s hs hc
  have C:=chord_threshold factSquare (factScore r d) (Fintype.card J:ℝ) B μ (signFacts s F) μn μs M upper
  unfold factScore at C
  simp_rw [signed_magnitude_formula s hs F] at C
  rw [dispatch_success_corr μ _ _ F e dec μs (uniform_query_normalized hn) (symmetric_query_normalized r d mass)]
  linarith
/-- The sign-magnitude table contains every nonnegative magnitude m with the
same parity as n: choose a subset of size t and flip its entries. -/
theorem magnitude_of_subset (t:ℕ) (ht:t≤Fintype.card J) :
    ∃ x:J→Bool, factMagnitude x=|(Fintype.card J:ℝ)-2*(t:ℝ)| := by
  obtain ⟨A,_,hA⟩:=exists_subset_card_eq (s:=(univ:Finset J)) (by simpa using ht)
  let x:J→Bool:=fun i=>decide (i∉A)
  refine ⟨x,?_⟩
  unfold factMagnitude
  congr 1
  have H (i:J):bitSign (x i)=1-2*(if i∈A then (1:ℝ) else 0):=by
    by_cases h:i∈A <;> norm_num [x,bitSign,h]
  simp_rw [H,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,←mul_sum]
  rw [sum_boole]
  have E:univ.filter (fun i=>i∈A)=A:=by ext i;simp
  rw [E,hA]
theorem fact_chord_nonempty (hn:1<Fintype.card J) :
    ∃ z:(J→Bool)×(J→Bool),admissiblePair factSquare (Fintype.card J:ℝ) z := by
  let n:=Fintype.card J
  let t:=n/2
  have ht:t≤n:=Nat.div_le_self n 2
  obtain ⟨x,hx⟩:=magnitude_of_subset t ht
  let y:J→Bool:=fun _=>true
  refine ⟨(x,y),?_⟩
  unfold admissiblePair factSquare
  dsimp only
  have N:1<(n:ℝ):=by exact_mod_cast hn
  have A:n=2*t+n%2:=by unfold t;omega
  have B:n%2≤1:=by omega
  have AA:(n:ℝ)=2*(t:ℝ)+(n%2:ℕ):=by exact_mod_cast A
  have C:(n:ℝ)-2*(t:ℝ)=(n%2:ℕ):=by linarith
  have D:factMagnitude x≤1:=by
    rw [hx]
    change |(n:ℝ)-2*(t:ℝ)|≤1
    rw [C,abs_of_nonneg (by positivity)]
    exact_mod_cast B
  constructor
  · have Z:0≤factMagnitude x:=abs_nonneg _
    have K:=mul_nonneg Z (sub_nonneg.mpr D)
    nlinarith
  · have Y:factMagnitude y=(n:ℝ):=by
      unfold factMagnitude
      simp [y,bitSign,n]
    rw [Y];nlinarith
/-- Full sharp finite formula for the best pairwise-independent fact law. -/
theorem exact_pairwise_chord (r d:ℝ) (hn:1<Fintype.card J)
    (mass:d+(Fintype.card J:ℝ)*r=1):
    ∃ z:(J→Bool)×(J→Bool),admissiblePair factSquare (Fintype.card J:ℝ) z ∧
      (∀ z':(J→Bool)×(J→Bool),admissiblePair factSquare (Fintype.card J:ℝ) z'→
        chordScore factSquare (factScore r d) (Fintype.card J:ℝ) z'≤
        chordScore factSquare (factScore r d) (Fintype.card J:ℝ) z) := by
  exact maximum_chord factSquare (factScore r d) _ (fact_chord_nonempty hn)
#print axioms orbit_magnitude_preserved
#print axioms orbit_score_preserved
#print axioms attain_fact_chord
#print axioms bound_fact_chord
#print axioms magnitude_of_subset
#print axioms fact_chord_nonempty
#print axioms exact_pairwise_chord
end
end DecisionDispatch
