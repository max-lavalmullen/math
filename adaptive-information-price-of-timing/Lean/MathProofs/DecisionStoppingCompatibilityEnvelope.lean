import MathProofs.DecisionStoppingCompatibilityInf
namespace DecisionStoppingGeneralPayoff
noncomputable section
open Finset DecisionStoppingTiming.Horizon

/-- A prefix extremizer bounds all earlier dates by its own value and all
later dates by the full-information oracle. This is a second upper bound
that needs no common least-favourable law. -/
theorem date_weight_prefix (d:ℕ→ℝ) (n j:ℕ) (J:j<n) (D0:d 0=0):
    (∑ i∈range (n+1),dateWeight d n i*(if i≤j then (1:ℝ) else 0))=1-max 0 (1-d (j+1)):=by
  rw [←weighted_profile]
  unfold meanProfileBound
  have E (k:ℕ):revealTimeMass (fun i=>if i≤j then (1:ℝ) else 0) k=
    if k=0 then 1 else if k=j+1 then -1 else 0:=by
    cases k with
    |zero=>simp [revealTimeMass]
    |succ k=>
      unfold revealTimeMass
      by_cases H:k=j
      · subst k;simp
      · by_cases K:k<j
        · have V:k+1≤j:=by omega
          simp [V,K.le,H]
        · have V:¬ k+1≤j:=by omega
          have W:¬ k≤j:=by omega
          simp [V,W,H]
  simp_rw [E,mul_ite,mul_one,mul_neg,mul_zero]
  have Q:(∑ k∈range (n+1),if k=0 then max 0 (1-d k) else if k=j+1 then -max 0 (1-d k) else 0)=
    ∑ k∈range (n+1),((if k=0 then max 0 (1-d k) else 0)+(if k=j+1 then -max 0 (1-d k) else 0)):=by
    apply sum_congr rfl;intro i _;by_cases H:i=0 <;> by_cases K:i=j+1 <;> simp_all
  simp only [mul_one]
  rw [Q,sum_add_distrib]
  simp [D0,show j+1<n+1 by omega]
  ring

theorem prefix_envelope_bound {J:Type*} (v:J→ℕ→ℝ) (c:ℕ→ℝ)
    (L B F R:ℝ) (n j:ℕ) (Jlt:j<n)
    (HL:0<L) (CM:∀ i,c i≤c (i+1)) (C0:c 0=0)
    (Rob:∀ q,R≤∑ i∈range (n+1),compatibilityWeight c L n i*v q i)
    (q:J) (Min: v q j≤B+c j)
    (Mono:Monotone (v q)) (Full:∀ i,v q i≤F):
    R-B≤(1-max 0 (1-c (j+1)/L))*c j+max 0 (1-c (j+1)/L)*(F-B):=by
  let d (i:ℕ):ℝ:=c i/L
  let w:=compatibilityWeight c L n
  let a:=max 0 (1-d (j+1))
  have P:(∑ i∈range (n+1),w i*(if i≤j then (1:ℝ) else 0))=1-a:=
    date_weight_prefix d n j Jlt (by simp [d,C0])
  have T:∑ i∈range (n+1),w i=1:=compatibility_weight_sum c L C0 n
  have E:(∑ i∈range (n+1),w i*(if i≤j then B+c j else F))=
    (1-a)*(B+c j)+a*F:=by
    have K:(∑ i∈range (n+1),w i*(if i≤j then B+c j else F))=
      ∑ i∈range (n+1),w i*((if i≤j then (1:ℝ) else 0)*(B+c j-F)+F):=by
      apply sum_congr rfl;intro i _;split_ifs <;> ring
    rw [K]
    simp_rw [mul_add,sum_add_distrib,←mul_assoc,←sum_mul,P,T,one_mul]
    ring
  have U:(∑ i∈range (n+1),w i*v q i)≤∑ i∈range (n+1),w i*(if i≤j then B+c j else F):=by
    apply sum_le_sum;intro i _
    apply mul_le_mul_of_nonneg_left _ (compatibility_weight_nonneg c L HL CM n i)
    split_ifs with H
    · exact (Mono H).trans Min
    · exact Full i
  rw [E] at U
  have W:=Rob q
  change _ ≤ (1-a)*c j+a*(F-B)
  linarith only [W,U]

#print axioms date_weight_prefix
#print axioms prefix_envelope_bound
end
end DecisionStoppingGeneralPayoff
