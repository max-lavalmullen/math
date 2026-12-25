import MathProofs.CorrelationGapBlockOrbitPairs
namespace MathProofs.CorrelationGapBlock
open Finset hiding expect
open MathProofs.CorrelationGapFinite
noncomputable section
set_option maxHeartbeats 1500000
variable {R:Type*}[Fintype R]

def orbitMixture {m l:ℕ}(w:R→ℝ)(seed:R→Bundle (Ground m l)):Law (Ground m l):=
  fun T=>∑ r,w r*orbitLaw (seed r) T

theorem mixture_expect {m l:ℕ}(w:R→ℝ)(seed:R→Bundle (Ground m l))
    (f:Bundle (Ground m l)→ℝ):
    expect (orbitMixture w seed) f=∑ r,w r*expect (orbitLaw (seed r)) f:=by
  unfold expect orbitMixture
  simp_rw [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro r _
  rw [mul_sum]
  apply sum_congr rfl
  intro T _
  ring

theorem mixture_PI {m l:ℕ}(hl:1<l)(w:R→ℝ)(seed:R→Bundle (Ground m l))(p:ℝ)
    (wn:∀r,0≤w r)(wm:∑r,w r=1)
    (first:∀i:Fin m,∑r,w r*occupancy (seed r) i=p)
    (second:∀i:Fin m,∑r,w r*(occupancy (seed r) i)^2=p^2+p*(1-p)/(l:ℝ))
    (cross:∀i j:Fin m,i≠j→∑r,w r*occupancy (seed r) i*occupancy (seed r) j=p^2):
    IsPI (orbitMixture w seed) (fun _=>p):=by
  have L:1<(l:ℝ):=by exact_mod_cast hl
  have Ln:(l:ℝ)≠0:=by linarith
  have L1:(l:ℝ)-1≠0:=by linarith
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro T
    unfold orbitMixture
    exact sum_nonneg (fun r _=>mul_nonneg (wn r) (orbit_nonneg _ _))
  · rw [←expect_const_one,mixture_expect]
    simp_rw [expect_const_one,orbit_mass,mul_one]
    exact wm
  · rintro ⟨i,a⟩
    unfold marginal
    rw [mixture_expect]
    simp_rw [show ∀r,expect (orbitLaw (seed r)) (fun T=>bit (T (i,a)))=
      occupancy (seed r) i from fun r=>orbit_marginal (by omega) (seed r) i a]
    exact first i
  · rintro ⟨i,a⟩ ⟨j,b⟩ H
    unfold pairMoment
    rw [mixture_expect]
    by_cases C:i=j
    · subst j
      have ab:a≠b:=fun z=>H (by rw [z])
      simp_rw [show ∀r,expect (orbitLaw (seed r)) (fun T=>bit (T (i,a)&&T (i,b)))=
        ((l:ℝ)*(occupancy (seed r) i)^2-occupancy (seed r) i)/((l:ℝ)-1)
        from fun r=>orbit_pair_within hl (seed r) i a b ab]
      rw [show (∑r,w r*(((l:ℝ)*(occupancy (seed r) i)^2-occupancy (seed r) i)/((l:ℝ)-1)))=
          ((l:ℝ)*(∑r,w r*(occupancy (seed r) i)^2)-(∑r,w r*occupancy (seed r) i))/((l:ℝ)-1) by
        calc
          _=∑r,((l:ℝ)*(w r*(occupancy (seed r) i)^2)-w r*occupancy (seed r) i)/((l:ℝ)-1):=by
            apply sum_congr rfl
            intro r _
            ring
          _=_:=by rw [←sum_div,sum_sub_distrib,←mul_sum]]
      rw [first i,second i]
      field_simp [Ln,L1]
      <;> ring
    · simp_rw [show ∀r,expect (orbitLaw (seed r)) (fun T=>bit (T (i,a)&&T (j,b)))=
        occupancy (seed r) i*occupancy (seed r) j
        from fun r=>orbit_pair_cross (by omega) (seed r) i j C a b,
        ←mul_assoc]
      exact (cross i j C).trans (by ring)

theorem mixture_coverage {m l:ℕ}(w:R→ℝ)(seed:R→Bundle (Ground m l)):
    expect (orbitMixture w seed) coverage=∑r,w r*coverage (seed r):=by
  rw [mixture_expect]
  simp_rw [orbit_coverage]

def countSeed {m l:ℕ}(c:Fin m→ℕ):Bundle (Ground m l):=
  fun a=>decide (a.2.val<c a.1)

theorem occupancy_countSeed {m l:ℕ}(c:Fin m→ℕ)(i:Fin m)(H:c i≤l):
    occupancy (countSeed (l:=l) c) i=(c i:ℝ)/(l:ℝ):=by
  unfold occupancy countSeed
  congr 1
  simp only [bit,decide_eq_true_eq]
  rw [Fin.sum_univ_eq_sum_range (fun j:ℕ=>if j<c i then (1:ℝ) else 0),Finset.sum_boole]
  have F:((range l).filter (fun j=>j<c i))=range (c i):=by
    ext j
    simp only [mem_filter,mem_range]
    omega
  rw [F,card_range]

#print axioms mixture_PI
#print axioms occupancy_countSeed
end
end MathProofs.CorrelationGapBlock
